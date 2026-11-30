use crate::package::{
    git::{self, checkout_refspec, fetch_repo},
    integrity,
    lockfile::{self, LockFile, LockPackage, LockSourceType},
    manifest::{
        DependencyGraph, Manifest, NormalizedManifest, PackageIdentifier, RefSpec, ResolvedPackage,
        ResolvedSource, Selector, SourceSpec, UnresolvedDependency, ValidatedDependencyGraph,
    },
    utils::{cache_home, canonicalize_git_url},
};
use compiler::{
    compile::source::DiskSources,
    constants::{LOCK_FILE, MANIFEST_FILE, PACKAGE_STORE},
    error::{CompileResult, ReportedError},
};
use ecow::EcoString;
use petgraph::algo::toposort;
use rustc_hash::{FxHashMap, FxHashSet};
use std::{collections::BTreeMap, path::PathBuf};

/// Serializes syncs that share a package cache: Git fetches and checkouts in
/// the package store, and installs of package sources.
const CACHE_LOCK_FILE: &str = "package-cache.lock";

#[derive(Clone, Copy, Debug, Default)]
pub struct SyncOptions {
    pub locked: bool,
    pub update_lock: bool,
    pub strict_env: bool,
}

impl SyncOptions {
    pub fn strict_mode(self) -> bool {
        (self.locked || self.strict_env) && !self.update_lock
    }
}

pub fn sync_dependencies(
    root: PathBuf,
    options: SyncOptions,
) -> Result<ValidatedDependencyGraph, ReportedError> {
    let root = std::fs::canonicalize(&root).map_err(|e| {
        eprintln!(
            "error: failed to canonicalize root path '{}': {}",
            root.display(),
            e
        );
        ReportedError
    })?;

    let lock_path = root.join(LOCK_FILE);
    let existing_lock = lockfile::load(&lock_path).map_err(|e| {
        eprintln!("error: {}", e);
        ReportedError
    })?;

    if options.strict_mode() && existing_lock.is_none() {
        eprintln!(
            "error: lockfile '{}' is required in strict mode; run without --locked (or with --update-lock) to create it",
            lock_path.display()
        );
        return Err(ReportedError);
    }

    let arena = Arenas {
        unresolved: Default::default(),
        resolved: Default::default(),
    };

    let mut actor = Actor {
        arenas: &arena,
        options,
        lockfile: existing_lock.clone(),
        root_package: None,
        resolution_map: Default::default(),
        package_manifests: Default::default(),
        package_dependencies: Default::default(),
        resolved_package_dependencies: Default::default(),
        expected_tree_hashes: Default::default(),
        installed_tree_hashes: Default::default(),
        warnings: Default::default(),
        cache_lock: None,
    };

    let graph = actor.sync(root)?;
    actor.emit_warnings();

    let desired_lock = actor.build_lockfile().map_err(|e| {
        eprintln!("error: failed to build lockfile: {}", e);
        ReportedError
    })?;

    let lock_changed = if let Some(current) = existing_lock {
        !lockfile::equivalent(&current, &desired_lock)
    } else {
        true
    };

    if lock_changed {
        if options.strict_mode() {
            eprintln!(
                "error: lockfile '{}' is out of date; run without --locked (or with --update-lock) to refresh it",
                lock_path.display()
            );
            return Err(ReportedError);
        }

        lockfile::write(&lock_path, &desired_lock).map_err(|e| {
            eprintln!("error: {}", e);
            ReportedError
        })?;

        eprintln!(
            "warning: updated dependency lockfile at '{}'",
            lock_path.display()
        );
    }

    Ok(graph)
}

struct Actor<'arena> {
    arenas: &'arena Arenas,
    options: SyncOptions,
    lockfile: Option<LockFile>,
    root_package: Option<RPkg<'arena>>,

    resolution_map: FxHashMap<UPkg<'arena>, RPkg<'arena>>,

    package_manifests: FxHashMap<RPkg<'arena>, NormalizedManifest>,
    package_dependencies: FxHashMap<RPkg<'arena>, Vec<(EcoString, UPkg<'arena>)>>,
    resolved_package_dependencies: FxHashMap<RPkg<'arena>, FxHashMap<EcoString, RPkg<'arena>>>,

    expected_tree_hashes: FxHashMap<RPkg<'arena>, String>,
    installed_tree_hashes: FxHashMap<RPkg<'arena>, String>,
    warnings: FxHashSet<String>,
    cache_lock: Option<std::fs::File>,
}

struct Arenas {
    unresolved: internment::Arena<UnresolvedDependency>,
    resolved: internment::Arena<ResolvedPackage>,
}

type UPkg<'a> = internment::ArenaIntern<'a, UnresolvedDependency>;
type RPkg<'a> = internment::ArenaIntern<'a, ResolvedPackage>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct GitGroupKey {
    package: PackageIdentifier,
    canonical_url: EcoString,
}

#[derive(Clone)]
struct GitRequest<'a> {
    udep: UPkg<'a>,
    refspec: RefSpec,
    requested: EcoString,
}

impl<'a> Actor<'a> {
    fn intern_udep(&self, value: UnresolvedDependency) -> UPkg<'a> {
        self.arenas.unresolved.intern(value)
    }

    fn intern_rdep(&self, value: ResolvedPackage) -> RPkg<'a> {
        self.arenas.resolved.intern(value)
    }
}

impl<'a> Actor<'a> {
    fn sync(&mut self, root: PathBuf) -> CompileResult<ValidatedDependencyGraph> {
        let root_package = self.load_root_package(root)?;
        self.resolve_package_selections(root_package)?;
        self.install_dependencies()?;
        self.cache_package_resolution_map();
        let graph = self.build_dependency_graph()?;
        let graph = self.validate_graph(graph)?;
        Ok(graph)
    }

    fn emit_warnings(&self) {
        let mut warnings: Vec<_> = self.warnings.iter().cloned().collect();
        warnings.sort();
        for warning in warnings {
            eprintln!("warning: {}", warning);
        }
    }

    fn warn_once(&mut self, warning: impl Into<String>) {
        self.warnings.insert(warning.into());
    }
}

impl<'a> Actor<'a> {
    fn load_root_package(&mut self, root_path: PathBuf) -> CompileResult<RPkg<'a>> {
        let root_manifest =
            Manifest::parse(&root_path.join(MANIFEST_FILE), &DiskSources).map_err(|e| {
            eprintln!(
                "error: failed to parse manifest at '{}': {}",
                root_path.display(),
                e
            );
            ReportedError
            })?;
        let root_manifest = root_manifest
            .normalize(&root_path, &DiskSources)
            .map_err(|e| {
            eprintln!(
                "error: failed to normalize manifest at '{}': {}",
                root_path.display(),
                e
            );
            ReportedError
        })?;
        let root_package = self.intern_rdep(ResolvedPackage {
            package: root_manifest.path.clone(),
            source: ResolvedSource::Path {
                abs: root_path.clone(),
            },
            kind: root_manifest.kind,
            no_std_prelude: root_manifest.no_std_prelude,
        });
        self.root_package = Some(root_package);
        self.package_manifests.insert(root_package, root_manifest);
        Ok(root_package)
    }

    fn resolve_package_selections(&mut self, root_package: RPkg<'a>) -> CompileResult<()> {
        let mut active_git_selections = FxHashMap::<GitGroupKey, RPkg<'a>>::default();

        for _ in 0..64 {
            self.resolution_map.clear();
            self.package_dependencies.clear();
            self.expected_tree_hashes.clear();

            let mut pending = vec![root_package];
            let mut seen_packages = FxHashSet::default();
            let mut git_groups = FxHashMap::<GitGroupKey, Vec<GitRequest<'a>>>::default();

            while let Some(package) = pending.pop() {
                if !seen_packages.insert(package) {
                    continue;
                }

                let manifest = self
                    .package_manifests
                    .get(&package)
                    .ok_or_else(|| {
                        eprintln!(
                            "error: internal resolver missing manifest for '{}'",
                            package.package.0
                        );
                        ReportedError
                    })?
                    .clone();
                let is_root_manifest = Some(package) == self.root_package;
                let mut deps_for_package = Vec::new();

                for (alias, dependency) in manifest.dependencies.clone().into_iter() {
                    if matches!(dependency.source, SourceSpec::Path { .. }) && !is_root_manifest {
                        eprintln!(
                            "error: dependency '{}' declares a transitive path dependency ('{}'), but path dependencies are only allowed in the root manifest",
                            manifest.path.0, dependency.package.0
                        );
                        return Err(ReportedError);
                    }

                    let udep = self.intern_udep(dependency);
                    deps_for_package.push((alias, udep));

                    match &udep.source {
                        SourceSpec::Path { .. } => {
                            let selection = self.resolve_path_dependency(udep).map_err(|err| {
                                eprintln!("error: failed to resolve path dependency: {}", err);
                                ReportedError
                            })?;
                            self.resolution_map.insert(udep, selection);
                            pending.push(selection);
                        }
                        SourceSpec::Git { url, refspec } => {
                            let canonical_url = canonicalize_git_url(url).map_err(|err| {
                                eprintln!("error: failed to resolve git dependency: {}", err);
                                ReportedError
                            })?;
                            let key = GitGroupKey {
                                package: udep.package.clone(),
                                canonical_url: canonical_url.into(),
                            };
                            let requested = refspec.request_string();
                            git_groups.entry(key.clone()).or_default().push(GitRequest {
                                udep,
                                refspec: refspec.clone(),
                                requested,
                            });

                            if let Some(selection) = active_git_selections.get(&key) {
                                pending.push(*selection);
                            }
                        }
                    }
                }

                self.package_dependencies.insert(package, deps_for_package);
            }

            let mut next_git_selections = FxHashMap::<GitGroupKey, RPkg<'a>>::default();
            for (key, requests) in git_groups {
                let (selection, manifest, expected_tree_hash) =
                    self.resolve_git_group(&key, &requests).map_err(|err| {
                        eprintln!("error: failed to resolve git dependency: {}", err);
                        ReportedError
                    })?;

                for request in requests {
                    self.resolution_map.insert(request.udep, selection);
                }

                self.package_manifests.entry(selection).or_insert(manifest);
                if let Some(hash) = expected_tree_hash {
                    self.expected_tree_hashes.insert(selection, hash);
                }
                next_git_selections.insert(key, selection);
            }

            let selected_manifest_not_traversed = next_git_selections
                .values()
                .any(|selection| !seen_packages.contains(selection));
            if next_git_selections == active_git_selections && !selected_manifest_not_traversed {
                return Ok(());
            }

            active_git_selections = next_git_selections;
        }

        eprintln!("error: dependency resolution did not converge");
        Err(ReportedError)
    }

    fn resolve_path_dependency(&mut self, dependency: UPkg<'a>) -> Result<RPkg<'a>, String> {
        let SourceSpec::Path { abs } = &dependency.source else {
            return Err(format!(
                "dependency '{}' is not a path dependency",
                dependency.package.0
            ));
        };
        let manifest = Manifest::parse(&abs.join(MANIFEST_FILE), &DiskSources)?;
        let manifest = manifest.normalize(abs, &DiskSources)?;
        let dependency = self.intern_rdep(ResolvedPackage {
            package: dependency.package.clone(),
            source: ResolvedSource::Path { abs: abs.clone() },
            kind: manifest.kind,
            no_std_prelude: manifest.no_std_prelude,
        });
        self.package_manifests.entry(dependency).or_insert(manifest);
        Ok(dependency)
    }

    fn resolve_git_group(
        &mut self,
        key: &GitGroupKey,
        requests: &[GitRequest<'a>],
    ) -> Result<(RPkg<'a>, NormalizedManifest, Option<String>), String> {
        let request_strings = normalized_request_strings(requests);
        for request in requests {
            if request.refspec.is_mutable() {
                self.warn_once(format!(
                    "dependency '{}' uses mutable selector '{}'",
                    key.package.0, request.requested
                ));
            }
        }

        let lock_hit = if self.options.update_lock {
            None
        } else {
            self.lockfile.as_ref().and_then(|lock| {
                lock.find_git_requests(&key.package.0, key.canonical_url.as_ref(), &request_strings)
                    .cloned()
            })
        };

        let (package_source, revision, selector, expected_tree_hash) = if let Some(entry) = lock_hit
        {
            let revision_str = entry.revision.as_ref().ok_or_else(|| {
                format!("lockfile entry for '{}' is missing revision", key.package.0)
            })?;
            let revision = git2::Oid::from_str(revision_str).map_err(|e| {
                format!(
                    "invalid lockfile revision '{}' for '{}': {}",
                    revision_str, key.package.0, e
                )
            })?;
            let package_source = self.ensure_package_cache(
                &key.package,
                key.canonical_url.as_ref(),
                Some(revision),
            )?;
            let repo = git2::Repository::open(&package_source).map_err(|err| {
                format!(
                    "failed to open package cache for '{}' at '{}': {}",
                    key.package.0,
                    package_source.display(),
                    err
                )
            })?;
            git::checkout_revision(&repo, revision)?;
            (
                package_source,
                revision,
                Selector::Commit(revision),
                entry.tree_hash.clone(),
            )
        } else {
            let package_source =
                self.ensure_package_cache(&key.package, key.canonical_url.as_ref(), None)?;
            let repo = git2::Repository::open(&package_source).map_err(|err| {
                format!(
                    "failed to open package cache for '{}' at '{}': {}",
                    key.package.0,
                    package_source.display(),
                    err
                )
            })?;
            let (revision, selector) = checkout_group_requests(&repo, key, requests)
                .map_err(|err| format!("failed to checkout dependency – {}", err))?;
            (package_source, revision, selector, None)
        };

        let manifest = Manifest::parse(&package_source.join(MANIFEST_FILE), &DiskSources)?;
        let manifest = manifest.normalize(&package_source, &DiskSources)?;
        let dependency = self.intern_rdep(ResolvedPackage {
            package: key.package.clone(),
            source: ResolvedSource::Git {
                url: key.canonical_url.clone(),
                revision,
                selector,
                requests: request_strings.into_iter().map(EcoString::from).collect(),
            },
            kind: manifest.kind,
            no_std_prelude: manifest.no_std_prelude,
        });

        Ok((dependency, manifest, expected_tree_hash))
    }

    fn ensure_package_cache(
        &mut self,
        package: &PackageIdentifier,
        canonical_url: &str,
        required_revision: Option<git2::Oid>,
    ) -> Result<PathBuf, String> {
        self.lock_cache()?;
        let store_root = cache_home()?.join(PACKAGE_STORE);
        std::fs::create_dir_all(&store_root).map_err(|e| {
            format!(
                "failed to create package cache root '{}': {}",
                store_root.display(),
                e
            )
        })?;

        let cache_key = lockfile::canonical_git_cache_key(&package.0, canonical_url);
        let cache_path = store_root.join(cache_key);
        if cache_path.exists() {
            let repo = git2::Repository::open(&cache_path).map_err(|err| {
                format!(
                    "failed to open package cache '{}': {}",
                    cache_path.display(),
                    err
                )
            })?;
            git::ensure_repo_origin(&repo, canonical_url).map_err(|e| {
                format!(
                    "package cache '{}' failed origin validation ({}). Remove that directory and retry",
                    cache_path.display(),
                    e
                )
            })?;
            if let Some(revision) = required_revision
                && git::revision_exists(&repo, revision)
            {
                return Ok(cache_path);
            }
            fetch_repo(&repo).map_err(|err| {
                format!(
                    "failed to fetch repository '{}' from '{}': {}",
                    canonical_url,
                    cache_path.display(),
                    err
                )
            })?;
        } else {
            eprintln!("Cloning package repository '{}'", canonical_url);
            git::clone_repo(canonical_url, &cache_path)
                .map_err(|err| format!("failed to clone '{}': {}", canonical_url, err))?;
        }

        if let Some(revision) = required_revision {
            let repo = git2::Repository::open(&cache_path).map_err(|err| {
                format!(
                    "failed to open package cache '{}': {}",
                    cache_path.display(),
                    err
                )
            })?;
            if !git::revision_exists(&repo, revision) {
                return Err(format!(
                    "locked revision {} for '{}' is unavailable in cache '{}'",
                    revision,
                    package.0,
                    cache_path.display()
                ));
            }
        }

        Ok(cache_path)
    }

    fn install_dependencies(&mut self) -> CompileResult<()> {
        let selections: Vec<_> = self.package_dependencies.keys().copied().collect();
        for selection in selections {
            let ResolvedSource::Git { revision, .. } = &selection.source else {
                continue;
            };
            let report = |error: String| {
                eprintln!("error: {error}");
                ReportedError
            };
            let expected_hash = self.expected_tree_hashes.get(&selection).cloned();
            let destination = selection.path().map_err(report)?;

            // Installs are renamed into place whole and never rewritten, so an
            // existing revision directory is complete. Reuse it unless it no
            // longer matches the lock.
            if destination.is_dir() {
                let installed = integrity::hash_directory(&destination).map_err(|e| {
                    report(format!(
                        "failed to compute integrity hash for '{}': {}",
                        selection.package.0, e
                    ))
                })?;
                if expected_hash.as_deref().is_none_or(|expected| expected == installed) {
                    self.installed_tree_hashes.insert(selection, installed);
                    continue;
                }
                eprintln!(
                    "warning: installed sources for '{}' do not match the lockfile; reinstalling",
                    selection.package.0
                );
            }

            self.lock_cache().map_err(report)?;
            let destination = git::install_revision(selection.as_ref().clone(), *revision)
                .map_err(|e| {
                    report(format!(
                        "failed to install git revision for '{}': {}",
                        selection.package.0, e
                    ))
                })?;
            let actual_hash = integrity::hash_directory(&destination).map_err(|e| {
                report(format!(
                    "failed to compute integrity hash for '{}': {}",
                    selection.package.0, e
                ))
            })?;
            if let Some(expected) = expected_hash.as_deref()
                && actual_hash != expected
            {
                return Err(report(format!(
                    "integrity verification failed for '{}' (expected '{}', found '{}')",
                    selection.package.0, expected, actual_hash
                )));
            }
            self.installed_tree_hashes.insert(selection, actual_hash);
        }

        Ok(())
    }

    /// Takes the cache-wide lock before the first read or write of the shared
    /// package store and installed sources; it is released when sync ends.
    fn lock_cache(&mut self) -> Result<(), String> {
        if self.cache_lock.is_some() {
            return Ok(());
        }
        let home = cache_home()?;
        std::fs::create_dir_all(&home)
            .map_err(|e| format!("failed to create package cache '{}': {}", home.display(), e))?;
        let path = home.join(CACHE_LOCK_FILE);
        let file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .map_err(|e| format!("failed to open package cache lock '{}': {}", path.display(), e))?;
        match file.try_lock() {
            Ok(()) => {}
            Err(std::fs::TryLockError::WouldBlock) => {
                eprintln!("Waiting for the package cache lock at '{}'", path.display());
                file.lock().map_err(|e| {
                    format!("failed to lock package cache '{}': {}", path.display(), e)
                })?;
            }
            Err(std::fs::TryLockError::Error(e)) => {
                return Err(format!(
                    "failed to lock package cache '{}': {}",
                    path.display(),
                    e
                ));
            }
        }
        self.cache_lock = Some(file);
        Ok(())
    }

    fn cache_package_resolution_map(&mut self) {
        for (&package, unresolved) in &self.package_dependencies {
            let mut resolved = FxHashMap::default();
            for (name, dependency) in unresolved {
                let Some(&dependency_resolution) = self.resolution_map.get(&dependency) else {
                    unreachable!("expected dependency resolution")
                };

                resolved.insert(name.clone(), dependency_resolution);
            }

            self.resolved_package_dependencies.insert(package, resolved);
        }
    }

    fn build_dependency_graph(&self) -> Result<DependencyGraph, ReportedError> {
        let mut graph = DependencyGraph::new();
        let mut nodes = FxHashMap::<RPkg<'a>, petgraph::graph::NodeIndex>::default();
        // ArenaIntern hashes its address. Iterating those maps directly makes
        // graph node IDs, topological tie breaks and metadata package indices
        // depend on allocation order. Give petgraph stable node/edge inputs.
        let mut packages = self
            .resolved_package_dependencies
            .keys()
            .copied()
            .map(|package| {
                package
                    .unique_identifier()
                    .map(|identity| ((package.package.0.clone(), identity), package))
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(|error| {
                eprintln!("error: failed to identify dependency graph node: {error}");
                ReportedError
            })?;
        packages.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        for (_, package) in &packages {
            nodes.insert(*package, graph.add_node(package.as_ref().clone()));
        }
        for (_, package) in packages {
            let mut dependencies: Vec<_> = self.resolved_package_dependencies[&package]
                .iter()
                .collect();
            dependencies.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
            for (name, dependency) in dependencies {
                graph.add_edge(nodes[dependency], nodes[&package], name.clone());
            }
        }

        Ok(graph)
    }

    fn validate_graph(&self, graph: DependencyGraph) -> CompileResult<ValidatedDependencyGraph> {
        match toposort(&graph, None) {
            Ok(order) => {
                debug_assert!(!order.is_empty(), "non empty compilation list");
                debug_assert!(
                    order.last().map(|&index| &graph[index])
                        == self.root_package.as_ref().map(|v| v.as_ref()),
                    "target package is last on compilation list"
                );

                Ok(ValidatedDependencyGraph {
                    graph,
                    ordered: order,
                })
            }
            Err(cycle) => {
                let index = cycle.node_id();
                let members = cycle_members(&graph, index);
                eprintln!("error: dependency cycle detected at {:?}", graph[index]);
                for member in members {
                    eprintln!("  - {:?}", member);
                }
                Err(ReportedError)
            }
        }
    }

    fn build_lockfile(&self) -> Result<LockFile, String> {
        let root = self
            .root_package
            .ok_or_else(|| "root package was not initialized".to_string())?;
        let lock_dir = root.path()?;

        let mut selections: Vec<_> = self
            .package_dependencies
            .keys()
            .copied()
            .filter(|selection| *selection != root)
            .collect();
        selections.sort_by(|a, b| a.package.0.cmp(&b.package.0));

        let mut node_map = FxHashMap::default();
        for selection in &selections {
            let node = lockfile::node_from_resolved(selection.as_ref(), &lock_dir)?;
            node_map.insert(*selection, node);
        }

        let mut output = LockFile::new();
        for selection in selections {
            let node = node_map
                .get(&selection)
                .cloned()
                .ok_or_else(|| format!("missing node id for '{}'", selection.package.0))?;

            let mut deps = BTreeMap::new();
            if let Some(dependency_map) = self.resolved_package_dependencies.get(&selection) {
                let mut sorted_deps: Vec<_> = dependency_map.iter().collect();
                sorted_deps.sort_by(|(a, _), (b, _)| a.cmp(b));

                for (alias, dependency) in sorted_deps {
                    if *dependency == root {
                        continue;
                    }
                    let dep_node = node_map.get(dependency).ok_or_else(|| {
                        format!(
                            "missing node id for transitive dependency '{}'",
                            dependency.package.0
                        )
                    })?;
                    deps.insert(alias.to_string(), dep_node.clone());
                }
            }

            let package = match &selection.source {
                ResolvedSource::Path { abs } => LockPackage {
                    node,
                    name: selection.package.0.to_string(),
                    kind: selection.kind,
                    no_std_prelude: selection.no_std_prelude,
                    source_type: LockSourceType::Path,
                    url: None,
                    path: Some(lockfile::lock_relative_path(&lock_dir, abs)),
                    requests: vec!["path".into()],
                    revision: None,
                    tree_hash: None,
                    deps,
                },
                ResolvedSource::Git {
                    url,
                    revision,
                    requests,
                    ..
                } => {
                    let tree_hash = self
                        .installed_tree_hashes
                        .get(&selection)
                        .cloned()
                        .ok_or_else(|| {
                            format!(
                                "missing installed hash for git dependency '{}'",
                                selection.package.0
                            )
                        })?;

                    LockPackage {
                        node,
                        name: selection.package.0.to_string(),
                        kind: selection.kind,
                        no_std_prelude: selection.no_std_prelude,
                        source_type: LockSourceType::Git,
                        url: Some(url.to_string()),
                        path: None,
                        requests: requests.iter().map(ToString::to_string).collect(),
                        revision: Some(revision.to_string()),
                        tree_hash: Some(tree_hash),
                        deps,
                    }
                }
            };

            output.package.push(package);
        }

        Ok(output.normalized())
    }
}

fn normalized_request_strings(requests: &[GitRequest<'_>]) -> Vec<String> {
    let mut out = requests
        .iter()
        .map(|request| request.requested.to_string())
        .collect::<Vec<_>>();
    out.sort();
    out.dedup();
    out
}

fn checkout_group_requests(
    repo: &git2::Repository,
    key: &GitGroupKey,
    requests: &[GitRequest<'_>],
) -> Result<(git2::Oid, Selector), String> {
    let mut version_reqs = Vec::new();
    let mut fixed_refspecs = Vec::new();
    let request_strings = normalized_request_strings(requests);

    for request in requests {
        match &request.refspec {
            RefSpec::Version(req) => version_reqs.push(req.clone()),
            _ => fixed_refspecs.push(request.refspec.clone()),
        }
    }

    let mut selected = if version_reqs.is_empty() {
        None
    } else {
        let (revision, tag) = git::checkout_version_reqs(repo, &version_reqs).map_err(|err| {
            format!(
                "no tag for '{}' from '{}' satisfies all requests [{}]: {}",
                key.package.0,
                key.canonical_url,
                request_strings.join(", "),
                err
            )
        })?;
        Some((revision, Selector::Tag(tag)))
    };

    for refspec in fixed_refspecs {
        let (revision, selector) = checkout_refspec(repo, &refspec).map_err(|err| {
            format!(
                "failed to resolve selector '{}' for '{}' from '{}': {}",
                refspec.request_string(),
                key.package.0,
                key.canonical_url,
                err
            )
        })?;

        if let Some((selected_revision, _)) = selected {
            if selected_revision != revision {
                return Err(format!(
                    "conflicting selectors for '{}' from '{}' [{}] resolve to different revisions",
                    key.package.0,
                    key.canonical_url,
                    request_strings.join(", ")
                ));
            }
        } else {
            selected = Some((revision, selector));
        }
    }

    selected.ok_or_else(|| {
        format!(
            "no requests collected for '{}' from '{}'",
            key.package.0, key.canonical_url
        )
    })
}

use petgraph::algo::tarjan_scc;

fn cycle_members(g: &DependencyGraph, start: petgraph::prelude::NodeIndex) -> Vec<ResolvedPackage> {
    let sccs = tarjan_scc(g);
    if let Some(scc) = sccs.into_iter().find(|c| c.contains(&start)) {
        return scc.into_iter().map(|ix| g[ix].clone()).collect();
    }
    vec![g[start].clone()]
}

#[cfg(test)]
mod tests {
    use super::{GitGroupKey, GitRequest, SyncOptions, checkout_group_requests};
    use crate::package::manifest::{PackageIdentifier, RefSpec, SourceSpec, UnresolvedDependency};
    use crate::package::{integrity, lockfile};
    use crate::test_support::TempDir;
    use compiler::compile::config::PackageKind;
    use compiler::constants::{PACKAGE_SOURCE, PACKAGE_STORE};
    use ecow::EcoString;
    use git2::{Oid, Repository, Signature};
    use std::ffi::OsString;
    use std::path::Path;
    use std::sync::{Mutex, OnceLock};

    fn commit_file(repo: &Repository, root: &Path, contents: &str) -> Oid {
        std::fs::write(root.join("package.toml"), contents).expect("write package");
        let mut index = repo.index().expect("index");
        index
            .add_path(Path::new("package.toml"))
            .expect("add package");
        index.write().expect("write index");
        let tree_oid = index.write_tree().expect("tree");
        let tree = repo.find_tree(tree_oid).expect("find tree");
        let sig = Signature::now("Taro Test", "taro@example.com").expect("signature");
        let parents = if let Ok(head) = repo.head() {
            vec![head.peel_to_commit().expect("parent")]
        } else {
            vec![]
        };
        let parent_refs = parents.iter().collect::<Vec<_>>();
        repo.commit(Some("HEAD"), &sig, &sig, "test commit", &tree, &parent_refs)
            .expect("commit")
    }

    fn tag(repo: &Repository, name: &str, oid: Oid) {
        let sig = Signature::now("Taro Test", "taro@example.com").expect("signature");
        let object = repo.find_object(oid, None).expect("object");
        repo.tag(name, &object, &sig, name, false).expect("tag");
    }

    fn write_manifest(path: &Path, contents: &str) {
        std::fs::create_dir_all(path).expect("manifest dir");
        std::fs::write(path.join("package.toml"), contents).expect("manifest");
    }

    fn tagged_repo(tags: &[&str]) -> (TempDir, Repository, Vec<Oid>) {
        let root = TempDir::new("git");
        let repo = Repository::init(&root).expect("repo");
        let mut revisions = Vec::new();
        for tag_name in tags {
            let revision = commit_file(
                &repo,
                &root,
                &format!(
                    "[package]\nname = \"github.com/example/dep\"\nkind = \"library\"\n# {tag_name}\n"
                ),
            );
            tag(&repo, tag_name, revision);
            revisions.push(revision);
        }
        (root, repo, revisions)
    }

    fn key() -> GitGroupKey {
        GitGroupKey {
            package: PackageIdentifier("github.com/example/dep".into()),
            canonical_url: EcoString::from("https://github.com/example/dep.git"),
        }
    }

    fn request<'a>(
        arena: &'a internment::Arena<UnresolvedDependency>,
        refspec: RefSpec,
    ) -> GitRequest<'a> {
        let key = key();
        let udep = arena.intern(UnresolvedDependency {
            package: key.package,
            source: SourceSpec::Git {
                url: key.canonical_url,
                refspec: refspec.clone(),
            },
        });
        GitRequest {
            udep,
            requested: refspec.request_string(),
            refspec,
        }
    }

    fn env_lock() -> &'static Mutex<()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
    }

    struct CacheHomeGuard {
        previous: Option<OsString>,
    }

    impl CacheHomeGuard {
        fn set(path: &Path) -> Self {
            let previous = std::env::var_os("TARO_CACHE");
            unsafe { std::env::set_var("TARO_CACHE", path) };
            Self { previous }
        }
    }

    impl Drop for CacheHomeGuard {
        fn drop(&mut self) {
            if let Some(previous) = self.previous.take() {
                unsafe { std::env::set_var("TARO_CACHE", previous) };
            } else {
                unsafe { std::env::remove_var("TARO_CACHE") };
            }
        }
    }

    #[test]
    fn group_versions_select_highest_tag_satisfying_all_ranges() {
        let (_root, repo, revisions) = tagged_repo(&["v1.0.0", "v1.1.0", "v1.2.0"]);
        let arena = internment::Arena::new();
        let requests = vec![
            request(&arena, RefSpec::Version("^1.0".parse().expect("req"))),
            request(
                &arena,
                RefSpec::Version(">=1.0.0, <1.2.0".parse().expect("req")),
            ),
        ];

        let (revision, selector) =
            checkout_group_requests(&repo, &key(), &requests).expect("compatible selection");

        assert_eq!(revision, revisions[1]);
        assert_eq!(
            selector,
            crate::package::manifest::Selector::Tag("v1.1.0".into())
        );
    }

    #[test]
    fn group_versions_respect_zero_major_compatibility() {
        let (_root, repo, revisions) = tagged_repo(&["v0.1.0", "v0.1.5", "v0.2.0"]);
        let arena = internment::Arena::new();
        let requests = vec![request(
            &arena,
            RefSpec::Version("^0.1.0".parse().expect("req")),
        )];

        let (revision, selector) =
            checkout_group_requests(&repo, &key(), &requests).expect("zero-major selection");

        assert_eq!(revision, revisions[1]);
        assert_eq!(
            selector,
            crate::package::manifest::Selector::Tag("v0.1.5".into())
        );
    }

    #[test]
    fn group_versions_reject_incompatible_ranges() {
        let (_root, repo, _revisions) = tagged_repo(&["v1.0.0", "v2.0.0"]);
        let arena = internment::Arena::new();
        let requests = vec![
            request(&arena, RefSpec::Version("^1.0".parse().expect("req"))),
            request(&arena, RefSpec::Version("=2.0.0".parse().expect("req"))),
        ];

        let err = checkout_group_requests(&repo, &key(), &requests)
            .expect_err("incompatible ranges should fail");

        assert!(err.contains("satisfies all requests"));
    }

    #[test]
    fn fixed_selectors_must_resolve_to_same_revision() {
        let (_root, repo, _revisions) = tagged_repo(&["v1.0.0", "v1.1.0"]);
        let arena = internment::Arena::new();
        let requests = vec![
            request(&arena, RefSpec::Tag("v1.0.0".into())),
            request(&arena, RefSpec::Tag("v1.1.0".into())),
        ];

        let err = checkout_group_requests(&repo, &key(), &requests)
            .expect_err("different fixed revisions should fail");

        assert!(err.contains("resolve to different revisions"));
    }

    #[test]
    fn fixed_and_version_selectors_can_coalesce_on_same_revision() {
        let (_root, repo, revisions) = tagged_repo(&["v1.0.0", "v1.1.0"]);
        let arena = internment::Arena::new();
        let requests = vec![
            request(&arena, RefSpec::Version("=1.0.0".parse().expect("req"))),
            request(&arena, RefSpec::Tag("v1.0.0".into())),
        ];

        let (revision, selector) = checkout_group_requests(&repo, &key(), &requests)
            .expect("same revision should coalesce");

        assert_eq!(revision, revisions[0]);
        assert_eq!(
            selector,
            crate::package::manifest::Selector::Tag("v1.0.0".into())
        );
    }

    #[test]
    fn sync_accepts_both_packages_as_path_dependencies() {
        let workspace = TempDir::new("both-path");
        let dep = workspace.join("dep");
        let root = workspace.join("root");

        write_manifest(
            &dep,
            "[package]\nname = \"github.com/example/dep\"\nkind = \"both\"\n",
        );
        write_manifest(
            &root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/dep\" = { path = \"../dep\" }\n",
        );

        let graph = match super::sync_dependencies(root, SyncOptions::default()) {
            Ok(graph) => graph,
            Err(_) => panic!("sync should succeed"),
        };

        let mut ordered = graph.ordered_packages();
        let (dep_node, dependency) = ordered.next().expect("dependency first");
        let (root_node, root) = ordered.next().expect("root last");
        assert!(ordered.next().is_none());
        assert_eq!(dependency.package.0.as_ref(), "github.com/example/dep");
        assert_eq!(dependency.kind, PackageKind::Both);
        assert_eq!(root.package.0.as_ref(), "github.com/example/root");
        assert!(
            graph
                .dependencies_for(dep_node)
                .expect("leaf dependencies")
                .is_empty()
        );
        let dependencies = graph
            .dependencies_for(root_node)
            .expect("root dependencies");
        assert_eq!(dependencies.len(), 1);
        assert_eq!(
            dependencies["dep"],
            dependency.unique_identifier().expect("identifier").as_str()
        );
    }

    #[test]
    fn path_dependency_locks_survive_moving_the_checkout() {
        let workspace = TempDir::new("moved-path-lock");
        let before = workspace.join("before");
        write_manifest(
            &before.join("dep"),
            "[package]\nname = \"github.com/example/dep\"\nkind = \"library\"\n",
        );
        write_manifest(
            &before.join("root"),
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/dep\" = { path = \"../dep\" }\n",
        );
        if super::sync_dependencies(before.join("root"), SyncOptions::default()).is_err() {
            panic!("the first sync writes the lock");
        }
        let lock = std::fs::read_to_string(before.join("root").join(super::LOCK_FILE)).expect("lock");
        assert!(lock.contains("path = \"../dep\""), "{lock}");

        // A committed lock must not depend on where the checkout lives.
        let after = workspace.join("after");
        std::fs::rename(&before, &after).expect("move checkout");
        let locked = SyncOptions {
            locked: true,
            ..SyncOptions::default()
        };
        assert!(
            super::sync_dependencies(after.join("root"), locked).is_ok(),
            "the moved lock is still current"
        );
    }

    /// A Git dependency whose locked revision is already in the package store.
    struct LockedGitFixture {
        home: std::path::PathBuf,
        root: std::path::PathBuf,
        installed_manifest: std::path::PathBuf,
    }

    fn locked_git_fixture(workspace: &Path) -> LockedGitFixture {
        let home = workspace.join("home");
        let root = workspace.join("root");
        let package_name = "github.com/example/dep";
        let canonical_url = "https://github.com/example/dep.git";
        let cache_path = home
            .join(PACKAGE_STORE)
            .join(lockfile::canonical_git_cache_key(
                package_name,
                canonical_url,
            ));
        std::fs::create_dir_all(&cache_path).expect("cache path");
        let repo = Repository::init(&cache_path).expect("cache repo");
        repo.remote("origin", canonical_url).expect("origin");
        let revision = commit_file(
            &repo,
            &cache_path,
            "[package]\nname = \"github.com/example/dep\"\nkind = \"library\"\n",
        );
        tag(&repo, "v1.2.0", revision);
        let tree_hash = integrity::hash_directory(&cache_path).expect("tree hash");

        write_manifest(
            &root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/dep\" = \"^1.2\"\n",
        );

        let mut lock = lockfile::LockFile::new();
        lock.package.push(lockfile::LockPackage {
            node: lockfile::node_from_git(package_name, canonical_url, &revision.to_string()),
            name: package_name.into(),
            kind: PackageKind::Library,
            no_std_prelude: false,
            source_type: lockfile::LockSourceType::Git,
            url: Some(canonical_url.into()),
            path: None,
            requests: vec!["version:^1.2".into()],
            revision: Some(revision.to_string()),
            tree_hash: Some(tree_hash),
            deps: Default::default(),
        });
        lockfile::write(&root.join("package.lock"), &lock).expect("lockfile");

        let installed_manifest = home
            .join(PACKAGE_SOURCE)
            .join(format!("{package_name}-{revision}"))
            .join("package.toml");
        LockedGitFixture {
            home,
            root,
            installed_manifest,
        }
    }

    const LOCKED: SyncOptions = SyncOptions {
        locked: true,
        update_lock: false,
        strict_env: false,
    };

    #[test]
    fn locked_sync_uses_cached_revision_without_fetching() {
        let _guard = env_lock()
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let workspace = TempDir::new("locked-cache");
        let fixture = locked_git_fixture(&workspace);
        let _home = CacheHomeGuard::set(&fixture.home);
        let graph = match super::sync_dependencies(fixture.root, LOCKED) {
            Ok(graph) => graph,
            Err(_) => panic!("locked sync should succeed"),
        };

        assert_eq!(graph.ordered.len(), 2);
    }

    #[test]
    fn syncs_wait_for_the_package_cache_lock() {
        let _guard = env_lock()
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let workspace = TempDir::new("cache-lock");
        let fixture = locked_git_fixture(&workspace);
        let _home = CacheHomeGuard::set(&fixture.home);

        // Another process's sync holds the cache.
        let holder = std::fs::File::create(fixture.home.join("package-cache.lock"))
            .expect("cache lock file");
        holder.lock().expect("hold the cache lock");
        let root = fixture.root.clone();
        let sync = std::thread::spawn(move || super::sync_dependencies(root, LOCKED).is_ok());
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert!(!sync.is_finished(), "a sync must wait for the cache lock");
        drop(holder);
        assert!(sync.join().expect("sync thread"), "the sync succeeds once the lock is free");
    }

    #[test]
    fn resyncing_leaves_installed_sources_in_place() {
        use std::os::unix::fs::MetadataExt;
        let _guard = env_lock()
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let workspace = TempDir::new("stable-install");
        let fixture = locked_git_fixture(&workspace);
        let _home = CacheHomeGuard::set(&fixture.home);
        assert!(super::sync_dependencies(fixture.root.clone(), LOCKED).is_ok());

        // A build is reading the installed sources. Holding the file open
        // keeps its inode allocated, so a reinstall cannot reuse it.
        let reading = std::fs::File::open(&fixture.installed_manifest).expect("installed sources");
        assert!(super::sync_dependencies(fixture.root, LOCKED).is_ok());
        assert_eq!(
            std::fs::metadata(&fixture.installed_manifest)
                .expect("still installed")
                .ino(),
            reading.metadata().expect("open sources").ino(),
            "a resync must not replace sources that a build may be reading"
        );
    }

    #[test]
    fn damaged_installed_sources_are_replaced_whole() {
        let _guard = env_lock()
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let workspace = TempDir::new("damaged-install");
        let fixture = locked_git_fixture(&workspace);
        let _home = CacheHomeGuard::set(&fixture.home);
        assert!(super::sync_dependencies(fixture.root.clone(), LOCKED).is_ok());
        let original = std::fs::read_to_string(&fixture.installed_manifest).expect("installed");

        std::fs::write(&fixture.installed_manifest, "damaged").expect("damage sources");
        assert!(super::sync_dependencies(fixture.root, LOCKED).is_ok());
        assert_eq!(
            std::fs::read_to_string(&fixture.installed_manifest).expect("reinstalled"),
            original
        );
        let parent = fixture.installed_manifest.parent().unwrap().parent().unwrap();
        let leftovers: Vec<_> = std::fs::read_dir(parent)
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .filter(|name| name.to_string_lossy().starts_with('.'))
            .collect();
        assert!(leftovers.is_empty(), "{leftovers:?}");
    }

    #[test]
    fn update_lock_disables_strict_mode_even_in_ci() {
        let options = SyncOptions {
            locked: false,
            update_lock: true,
            strict_env: true,
        };

        assert!(!options.strict_mode());
    }
}
