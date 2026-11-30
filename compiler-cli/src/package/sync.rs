use crate::package::{
    git::{self, RemoteRefs, Route},
    lockfile::{self, LoadError, LockFile, LockPackage, LockSourceType},
    manifest::{
        DependencyGraph, Manifest, NormalizedManifest, PackageIdentifier, RefSpec, ResolvedPackage,
        ResolvedSource, SourceSpec, UnresolvedDependency, ValidatedDependencyGraph, installed_path,
    },
    tree,
    utils::{cache_home, derive_git_url},
};
use compiler::{
    compile::source::DiskSources,
    constants::{LOCK_FILE, MANIFEST_FILE},
    error::{CompileResult, ReportedError},
};
use ecow::EcoString;
use petgraph::algo::toposort;
use rustc_hash::{FxHashMap, FxHashSet};
use std::{collections::BTreeMap, path::PathBuf};

/// Serializes syncs that share a package cache: Git fetches in the package
/// store, and installs of package sources.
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
    let existing_lock = match lockfile::load(&lock_path) {
        Ok(lock) => lock,
        Err(LoadError::Outdated(version)) if !options.strict_mode() => {
            eprintln!(
                "warning: regenerating lockfile '{}' (version {} is no longer supported)",
                lock_path.display(),
                version
            );
            None
        }
        Err(error @ LoadError::Outdated(_)) => {
            eprintln!(
                "error: lockfile '{}': {}; run with --update-lock to regenerate it",
                lock_path.display(),
                error
            );
            return Err(ReportedError);
        }
        Err(error) => {
            eprintln!("error: {}", error);
            return Err(ReportedError);
        }
    };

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
        transports: Default::default(),
        remote_refs: Default::default(),
        verified_installs: Default::default(),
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

    /// URLs the root manifest fetches packages from instead of the URL their
    /// names imply.
    transports: FxHashMap<PackageIdentifier, EcoString>,
    /// Each remote is listed once per sync, however often resolution loops.
    remote_refs: FxHashMap<PackageIdentifier, RemoteRefs>,
    /// Installed directories already checked against a tree hash.
    verified_installs: FxHashMap<PathBuf, String>,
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

/// Git requests are grouped by package name alone: one name is one package,
/// whatever URL it is fetched from.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct GitGroupKey {
    package: PackageIdentifier,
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
                        SourceSpec::Git { transport, refspec } => {
                            if let Some(transport) = transport {
                                if !is_root_manifest {
                                    eprintln!(
                                        "error: dependency '{}' sets `git` for '{}', but only the root manifest may choose where a package is fetched from",
                                        manifest.path.0, udep.package.0
                                    );
                                    return Err(ReportedError);
                                }
                                self.transports
                                    .insert(udep.package.clone(), transport.clone());
                            }
                            let key = GitGroupKey {
                                package: udep.package.clone(),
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
                let (selection, manifest) =
                    self.resolve_git_group(&key, &requests).map_err(|err| {
                        eprintln!("error: failed to resolve git dependency: {}", err);
                        ReportedError
                    })?;

                for request in requests {
                    self.resolution_map.insert(request.udep, selection);
                }

                self.package_manifests.entry(selection).or_insert(manifest);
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
    /// The URL `package` is fetched from: the root manifest's `git` override,
    /// or the HTTPS URL its name implies.
    fn fetch_url(&self, package: &PackageIdentifier) -> Result<EcoString, String> {
        if let Some(url) = self.transports.get(package) {
            return Ok(url.clone());
        }
        derive_git_url(&package.0).ok_or_else(|| {
            format!(
                "cannot derive a Git URL for '{}'; set `git` in the root manifest",
                package.0
            )
        })
    }

    fn resolve_git_group(
        &mut self,
        key: &GitGroupKey,
        requests: &[GitRequest<'a>],
    ) -> Result<(RPkg<'a>, NormalizedManifest), String> {
        let request_strings = normalized_request_strings(requests);
        for request in requests {
            if request.refspec.is_mutable() {
                self.warn_once(format!(
                    "dependency '{}' uses mutable selector '{}'",
                    key.package.0, request.requested
                ));
            }
        }

        let name = key.package.0.clone();
        let url = self.fetch_url(&key.package)?;
        let lock_hit = if self.options.update_lock {
            None
        } else {
            self.lockfile.as_ref().and_then(|lock| {
                lock.find_git_requests(&name, &url, &request_strings)
                    .cloned()
            })
        };

        let (revision, tag, locked_hash) = if let Some(entry) = lock_hit {
            let revision_str = entry.revision.as_ref().ok_or_else(|| {
                format!("lockfile entry for '{}' is missing revision", name)
            })?;
            let revision = git2::Oid::from_str(revision_str).map_err(|e| {
                format!(
                    "invalid lockfile revision '{}' for '{}': {}",
                    revision_str, name, e
                )
            })?;
            let tree_hash = entry.tree_hash.clone().ok_or_else(|| {
                format!("lockfile entry for '{}' is missing tree_hash", name)
            })?;
            self.ensure_locked_install(&name, &url, revision, entry.tag.as_deref(), &tree_hash)?;
            (revision, entry.tag.map(EcoString::from), Some(tree_hash))
        } else {
            self.lock_cache()?;
            let store = git::open_store(&name)?;
            if !self.remote_refs.contains_key(&key.package) {
                let refs = git::list_remote(&store, &url)?;
                self.remote_refs.insert(key.package.clone(), refs);
            }
            let selection = select_revision(&self.remote_refs[&key.package], key, &url, requests)?;
            git::fetch_commit(&store, &url, selection.revision, &selection.routes)?;
            (selection.revision, selection.tag.map(EcoString::from), None)
        };

        // A fresh selection is read from Git objects; a locked one from its
        // verified install.
        let destination = installed_path(&name, revision)?;
        let manifest_text = if locked_hash.is_some() {
            let path = destination.join(MANIFEST_FILE);
            std::fs::read_to_string(&path)
                .map_err(|e| format!("failed to read '{}': {}", path.display(), e))?
        } else {
            let store = git::open_store(&name)?;
            tree::read_text(&store, revision, MANIFEST_FILE)?.ok_or_else(|| {
                format!("'{}' at {} has no {}", url, revision, MANIFEST_FILE)
            })?
        };
        let manifest = toml::from_str::<Manifest>(&manifest_text).map_err(|e| {
            format!("failed to parse the manifest of '{}' at {}: {}", name, revision, e)
        })?;
        let manifest = manifest.normalize(&destination, &DiskSources)?;
        if manifest.path != key.package {
            return Err(format!(
                "'{}' at {} is the package '{}', not '{}'",
                url, revision, manifest.path.0, name
            ));
        }

        let dependency = self.intern_rdep(ResolvedPackage {
            package: key.package.clone(),
            source: ResolvedSource::Git {
                url,
                revision,
                tag,
                requests: request_strings.into_iter().map(EcoString::from).collect(),
            },
            kind: manifest.kind,
            no_std_prelude: manifest.no_std_prelude,
        });
        if let Some(hash) = locked_hash {
            self.installed_tree_hashes.insert(dependency, hash);
        }

        Ok((dependency, manifest))
    }

    /// Whether `destination` holds exactly the sources `tree_hash` describes.
    fn install_verified(&mut self, destination: &PathBuf, tree_hash: &str) -> bool {
        if self.verified_installs.get(destination).map(String::as_str) == Some(tree_hash) {
            return true;
        }
        let verified = destination.is_dir()
            && tree::hash_installed(destination).is_ok_and(|hash| hash == tree_hash);
        if verified {
            self.verified_installs
                .insert(destination.clone(), tree_hash.to_string());
        }
        verified
    }

    /// Makes the locked revision's sources available. A verified install is
    /// used as is, without the cache lock, the package store or the network.
    /// Otherwise the locked commit is fetched by its SHA, or through its
    /// recorded tag if that still points at it, and checked against the
    /// locked tree hash before it is installed.
    fn ensure_locked_install(
        &mut self,
        name: &str,
        url: &str,
        revision: git2::Oid,
        tag: Option<&str>,
        tree_hash: &str,
    ) -> Result<(), String> {
        let destination = installed_path(name, revision)?;
        if self.install_verified(&destination, tree_hash) {
            return Ok(());
        }
        self.lock_cache()?;
        // Another sync may have installed it while this one waited.
        if self.install_verified(&destination, tree_hash) {
            return Ok(());
        }
        if destination.exists() {
            eprintln!(
                "warning: installed sources for '{}' do not match the lockfile; reinstalling",
                name
            );
        }
        let store = git::open_store(name)?;
        let mut routes = vec![Route::Commit];
        if let Some(tag) = tag {
            routes.push(Route::Ref(format!("refs/tags/{tag}")));
        }
        git::fetch_commit(&store, url, revision, &routes)?;
        git::install(&store, revision, &destination, Some(tree_hash))
            .map_err(|e| format!("failed to install '{}': {}", name, e))?;
        self.verified_installs
            .insert(destination, tree_hash.to_string());
        Ok(())
    }

    /// Installs freshly selected revisions; locked ones were installed and
    /// verified during resolution.
    fn install_dependencies(&mut self) -> CompileResult<()> {
        let report = |error: String| {
            eprintln!("error: {error}");
            ReportedError
        };
        let selections: Vec<_> = self.package_dependencies.keys().copied().collect();
        for selection in selections {
            let ResolvedSource::Git { revision, .. } = &selection.source else {
                continue;
            };
            if self.installed_tree_hashes.contains_key(&selection) {
                continue;
            }
            let name = &selection.package.0;
            let destination = selection.path().map_err(report)?;
            self.lock_cache().map_err(report)?;
            let store = git::open_store(name).map_err(report)?;
            let expected = tree::hash_commit(&store, *revision)
                .map_err(|e| report(format!("'{}' at {}: {}", name, revision, e)))?;
            if !self.install_verified(&destination, &expected) {
                if destination.exists() {
                    eprintln!(
                        "warning: installed sources for '{}' are damaged; reinstalling",
                        name
                    );
                }
                git::install(&store, *revision, &destination, Some(&expected))
                    .map_err(|e| report(format!("failed to install '{}': {}", name, e)))?;
                self.verified_installs
                    .insert(destination, expected.clone());
            }
            self.installed_tree_hashes.insert(selection, expected);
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
                    tag: None,
                    version: None,
                    tree_hash: None,
                    deps,
                },
                ResolvedSource::Git {
                    url,
                    revision,
                    tag,
                    requests,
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
                        tag: tag.as_ref().map(ToString::to_string),
                        version: tag
                            .as_deref()
                            .and_then(git::parse_tag_version)
                            .map(|version| version.to_string()),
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


/// The revision a group of Git requests agrees on.
#[derive(Debug)]
struct Selection {
    revision: git2::Oid,
    /// The tag it was selected through, recorded in the lockfile.
    tag: Option<String>,
    /// How to fetch it, preferring advertised refs.
    routes: Vec<Route>,
}

/// Picks the one revision that satisfies every request in a group, from the
/// remote's advertised refs.
fn select_revision(
    refs: &RemoteRefs,
    key: &GitGroupKey,
    url: &str,
    requests: &[GitRequest<'_>],
) -> Result<Selection, String> {
    let request_strings = normalized_request_strings(requests);
    let mut version_reqs = Vec::new();
    let mut fixed_refspecs = Vec::new();
    for request in requests {
        match &request.refspec {
            RefSpec::Version(req) => version_reqs.push(req.clone()),
            _ => fixed_refspecs.push(request.refspec.clone()),
        }
    }

    let mut selected = if version_reqs.is_empty() {
        None
    } else {
        Some(select_version(refs, &version_reqs).map_err(|err| {
            format!(
                "no tag for '{}' from '{}' satisfies all requests [{}]: {}",
                key.package.0,
                url,
                request_strings.join(", "),
                err
            )
        })?)
    };

    for refspec in fixed_refspecs {
        let candidate = select_fixed(refs, &refspec).map_err(|err| {
            format!(
                "failed to resolve selector '{}' for '{}' from '{}': {}",
                refspec.request_string(),
                key.package.0,
                url,
                err
            )
        })?;
        match &mut selected {
            Some(selection) if selection.revision != candidate.revision => {
                return Err(format!(
                    "conflicting selectors for '{}' from '{}' [{}] resolve to different revisions",
                    key.package.0,
                    url,
                    request_strings.join(", ")
                ));
            }
            Some(selection) => {
                if selection.tag.is_none() {
                    selection.tag = candidate.tag;
                }
                selection.routes.extend(candidate.routes);
            }
            None => selected = Some(candidate),
        }
    }

    let mut selected = selected.ok_or_else(|| {
        format!("no requests collected for '{}' from '{}'", key.package.0, url)
    })?;
    if !selected.routes.iter().any(|route| matches!(route, Route::Commit)) {
        selected.routes.push(Route::Commit);
    }
    Ok(selected)
}

/// The highest tagged version satisfying every requirement. `1.2.0` and
/// `v1.2.0` name the same version, so they must point at the same commit.
fn select_version(refs: &RemoteRefs, reqs: &[semver::VersionReq]) -> Result<Selection, String> {
    let mut best: Option<(semver::Version, Vec<(&str, git2::Oid)>)> = None;
    for (tag, &commit) in &refs.tags {
        let Some(version) = git::parse_tag_version(tag) else {
            continue;
        };
        if !reqs.iter().all(|req| req.matches(&version)) {
            continue;
        }
        match &mut best {
            Some((current, tags)) => match version.cmp_precedence(current) {
                std::cmp::Ordering::Equal => tags.push((tag, commit)),
                std::cmp::Ordering::Greater => best = Some((version, vec![(tag, commit)])),
                std::cmp::Ordering::Less => {}
            },
            None => best = Some((version, vec![(tag, commit)])),
        }
    }

    let Some((_, mut tags)) = best else {
        return Err(format!(
            "no tag satisfies version requirements: {}",
            reqs.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        ));
    };
    tags.sort();
    let (tag, revision) = *tags.last().expect("at least one tag");
    if let Some((other, _)) = tags.iter().find(|(_, commit)| *commit != revision) {
        return Err(format!(
            "tags `{other}` and `{tag}` name the same version but point at different commits"
        ));
    }
    Ok(Selection {
        revision,
        tag: Some(tag.to_string()),
        routes: vec![Route::Ref(format!("refs/tags/{tag}"))],
    })
}

fn select_fixed(refs: &RemoteRefs, refspec: &RefSpec) -> Result<Selection, String> {
    let branch = |name: &str| {
        refs.branches
            .get(name)
            .map(|&revision| Selection {
                revision,
                tag: None,
                routes: vec![Route::Ref(format!("refs/heads/{name}"))],
            })
            .ok_or_else(|| format!("the remote has no branch `{name}`"))
    };
    match refspec {
        RefSpec::Tag(tag) => refs
            .tags
            .get(tag.as_str())
            .map(|&revision| Selection {
                revision,
                tag: Some(tag.to_string()),
                routes: vec![Route::Ref(format!("refs/tags/{tag}"))],
            })
            .ok_or_else(|| format!("the remote has no tag `{tag}`")),
        RefSpec::Branch(name) => branch(name),
        RefSpec::DefaultBranch => refs
            .default_branch
            .as_deref()
            .ok_or_else(|| "the remote does not name a default branch".to_string())
            .and_then(branch),
        RefSpec::Commit(commit) => git2::Oid::from_str(commit)
            .map(|revision| Selection {
                revision,
                tag: None,
                routes: vec![Route::Commit],
            })
            .map_err(|e| format!("invalid commit `{commit}`: {e}")),
        RefSpec::Version(_) => Err("version requests are selected together".into()),
    }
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
    use super::{GitGroupKey, GitRequest, SyncOptions, select_revision};
    use crate::package::git::{RemoteRefs, Route};
    use crate::package::manifest::{PackageIdentifier, RefSpec, SourceSpec, UnresolvedDependency};
    use crate::package::lockfile;
    use crate::test_support::TempDir;
    use compiler::compile::config::PackageKind;
    use compiler::constants::{PACKAGE_SOURCE, PACKAGE_STORE};
    use git2::{Oid, Repository, Signature};
    use std::ffi::OsString;
    use std::path::{Path, PathBuf};
    use std::sync::{Mutex, MutexGuard, OnceLock};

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
        repo.tag(name, &object, &sig, name, true).expect("tag");
    }

    fn write_manifest(path: &Path, contents: &str) {
        std::fs::create_dir_all(path).expect("manifest dir");
        std::fs::write(path.join("package.toml"), contents).expect("manifest");
    }

    fn oid(byte: u8) -> Oid {
        Oid::from_bytes(&[byte; 20]).expect("oid")
    }

    fn refs(tags: &[(&str, u8)]) -> RemoteRefs {
        RemoteRefs {
            tags: tags
                .iter()
                .map(|(name, byte)| (name.to_string(), oid(*byte)))
                .collect(),
            ..RemoteRefs::default()
        }
    }

    fn key() -> GitGroupKey {
        GitGroupKey {
            package: PackageIdentifier("github.com/example/dep".into()),
        }
    }

    fn request<'a>(
        arena: &'a internment::Arena<UnresolvedDependency>,
        refspec: RefSpec,
    ) -> GitRequest<'a> {
        let udep = arena.intern(UnresolvedDependency {
            package: key().package,
            source: SourceSpec::Git {
                transport: None,
                refspec: refspec.clone(),
            },
        });
        GitRequest {
            udep,
            requested: refspec.request_string(),
            refspec,
        }
    }

    fn select(refs: &RemoteRefs, refspecs: &[RefSpec]) -> Result<super::Selection, String> {
        let arena = internment::Arena::new();
        let requests: Vec<_> = refspecs
            .iter()
            .map(|refspec| request(&arena, refspec.clone()))
            .collect();
        select_revision(refs, &key(), "https://github.com/example/dep.git", &requests)
    }

    fn version(req: &str) -> RefSpec {
        RefSpec::Version(req.parse().expect("req"))
    }

    fn env_lock() -> MutexGuard<'static, ()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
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
        let refs = refs(&[("v1.0.0", 1), ("v1.1.0", 2), ("v1.2.0", 3)]);
        let selection = select(&refs, &[version("^1.0"), version(">=1.0.0, <1.2.0")])
            .expect("compatible selection");
        assert_eq!(selection.revision, oid(2));
        assert_eq!(selection.tag.as_deref(), Some("v1.1.0"));
        assert!(matches!(&selection.routes[0], Route::Ref(name) if name == "refs/tags/v1.1.0"));
    }

    #[test]
    fn group_versions_respect_zero_major_compatibility() {
        let refs = refs(&[("v0.1.0", 1), ("v0.1.5", 2), ("v0.2.0", 3)]);
        let selection = select(&refs, &[version("^0.1.0")]).expect("zero-major selection");
        assert_eq!(selection.revision, oid(2));
        assert_eq!(selection.tag.as_deref(), Some("v0.1.5"));
    }

    #[test]
    fn group_versions_reject_incompatible_ranges() {
        let refs = refs(&[("v1.0.0", 1), ("v2.0.0", 2)]);
        let err = select(&refs, &[version("^1.0"), version("=2.0.0")])
            .expect_err("incompatible ranges should fail");
        assert!(err.contains("satisfies all requests"), "{err}");
    }

    #[test]
    fn both_tag_spellings_of_a_version_must_agree() {
        let agreeing = refs(&[("1.2.0", 1), ("v1.2.0", 1)]);
        let selection = select(&agreeing, &[version("^1")]).expect("same commit");
        assert_eq!(selection.tag.as_deref(), Some("v1.2.0"));

        let conflicting = refs(&[("1.2.0", 1), ("v1.2.0", 2)]);
        let err = select(&conflicting, &[version("^1")]).expect_err("different commits");
        assert!(err.contains("point at different commits"), "{err}");
    }

    #[test]
    fn fixed_selectors_must_resolve_to_same_revision() {
        let refs = refs(&[("v1.0.0", 1), ("v1.1.0", 2)]);
        let err = select(
            &refs,
            &[RefSpec::Tag("v1.0.0".into()), RefSpec::Tag("v1.1.0".into())],
        )
        .expect_err("different fixed revisions should fail");
        assert!(err.contains("resolve to different revisions"), "{err}");
    }

    #[test]
    fn fixed_and_version_selectors_can_coalesce_on_same_revision() {
        let refs = refs(&[("v1.0.0", 1), ("v1.1.0", 2)]);
        let selection = select(&refs, &[version("=1.0.0"), RefSpec::Tag("v1.0.0".into())])
            .expect("same revision should coalesce");
        assert_eq!(selection.revision, oid(1));
        assert_eq!(selection.tag.as_deref(), Some("v1.0.0"));
    }

    #[test]
    fn default_branch_follows_the_remote_head() {
        let mut refs = refs(&[]);
        refs.branches.insert("trunk".into(), oid(7));
        refs.branches.insert("main".into(), oid(8));
        refs.default_branch = Some("trunk".into());
        let selection = select(&refs, &[RefSpec::DefaultBranch]).expect("default branch");
        assert_eq!(selection.revision, oid(7));
        assert_eq!(selection.tag, None);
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

    /// A local upstream repository tagged `v1.2.0`, and a root package that
    /// fetches it through a `git` transport override.
    struct GitFixture {
        _workspace: TempDir,
        _home_guard: CacheHomeGuard,
        _env: MutexGuard<'static, ()>,
        home: PathBuf,
        root: PathBuf,
        upstream: PathBuf,
        revision: Oid,
    }

    const DEP_MANIFEST: &str =
        "[package]\nname = \"github.com/example/dep\"\nversion = \"1.2.0\"\nkind = \"library\"\n";

    fn git_fixture(label: &str, dep_manifest: &str) -> GitFixture {
        let env = env_lock();
        let workspace = TempDir::new(label);
        let home = workspace.join("home");
        let root = workspace.join("root");
        let upstream = workspace.join("upstream");
        std::fs::create_dir_all(&upstream).expect("upstream");
        let repo = Repository::init(&upstream).expect("upstream repo");
        let revision = commit_file(&repo, &upstream, dep_manifest);
        tag(&repo, "v1.2.0", revision);
        write_manifest(
            &root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/dep\" = {{ version = \"^1.2\", git = \"{}\" }}\n",
                upstream.display()
            ),
        );
        let home_guard = CacheHomeGuard::set(&home);
        GitFixture {
            _workspace: workspace,
            _home_guard: home_guard,
            _env: env,
            home,
            root,
            upstream,
            revision,
        }
    }

    impl GitFixture {
        fn installed_manifest(&self) -> PathBuf {
            self.home
                .join(PACKAGE_SOURCE)
                .join(format!("github.com/example/dep-{}", self.revision))
                .join("package.toml")
        }

        fn sync(&self, options: SyncOptions) -> bool {
            super::sync_dependencies(self.root.clone(), options).is_ok()
        }

        fn lock(&self) -> lockfile::LockFile {
            lockfile::load(&self.root.join("package.lock"))
                .expect("lockfile")
                .expect("lockfile exists")
        }
    }

    const LOCKED: SyncOptions = SyncOptions {
        locked: true,
        update_lock: false,
        strict_env: false,
    };

    #[test]
    fn fresh_syncs_lock_the_selected_tag() {
        let fixture = git_fixture("fresh-sync", DEP_MANIFEST);
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        assert_eq!(lock.version, 3);
        let entry = &lock.package[0];
        assert_eq!(entry.revision, Some(fixture.revision.to_string()));
        assert_eq!(entry.tag.as_deref(), Some("v1.2.0"));
        assert_eq!(entry.version.as_deref(), Some("1.2.0"));
        assert_eq!(entry.url.as_deref(), Some(fixture.upstream.to_str().unwrap()));
        assert!(entry.tree_hash.as_deref().unwrap().starts_with("tree1:"));
        assert!(fixture.installed_manifest().is_file());
        assert!(fixture.sync(LOCKED), "the written lock is current");
    }

    #[test]
    fn locked_builds_never_touch_the_remote_or_the_store() {
        let fixture = git_fixture("locked-offline", DEP_MANIFEST);
        assert!(fixture.sync(SyncOptions::default()));
        std::fs::remove_dir_all(&fixture.upstream).expect("remove upstream");
        std::fs::remove_dir_all(fixture.home.join(PACKAGE_STORE)).expect("remove store");
        assert!(
            fixture.sync(LOCKED),
            "a verified install needs neither the remote nor the package store"
        );
    }

    #[test]
    fn cold_locked_installs_fetch_the_locked_commit_after_its_tag_moves() {
        let fixture = git_fixture("cold-locked", DEP_MANIFEST);
        assert!(fixture.sync(SyncOptions::default()));
        let original = std::fs::read_to_string(fixture.installed_manifest()).expect("installed");

        // A fresh machine: no store and no installs. Upstream moved the tag.
        std::fs::remove_dir_all(&fixture.home).expect("clear the cache");
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let moved = commit_file(&repo, &fixture.upstream, &format!("{DEP_MANIFEST}# moved\n"));
        tag(&repo, "v1.2.0", moved);

        assert!(fixture.sync(LOCKED));
        assert_eq!(
            std::fs::read_to_string(fixture.installed_manifest()).expect("reinstalled"),
            original,
            "the locked commit is installed, not the moved tag"
        );
    }

    #[test]
    fn dependencies_must_be_the_package_they_are_requested_as() {
        let fixture = git_fixture(
            "renamed-dep",
            "[package]\nname = \"github.com/example/other\"\nkind = \"library\"\n",
        );
        assert!(!fixture.sync(SyncOptions::default()));
        assert!(!fixture.root.join("package.lock").exists());
    }

    #[test]
    fn only_the_root_manifest_chooses_where_packages_come_from() {
        let fixture = git_fixture("transitive-transport", DEP_MANIFEST);
        let middle = fixture.root.parent().unwrap().join("middle");
        write_manifest(
            &middle,
            &format!(
                "[package]\nname = \"github.com/example/middle\"\nkind = \"library\"\n\n[require]\n\"github.com/example/dep\" = {{ version = \"^1.2\", git = \"{}\" }}\n",
                fixture.upstream.display()
            ),
        );
        write_manifest(
            &fixture.root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/middle\" = { path = \"../middle\" }\n",
        );
        assert!(!fixture.sync(SyncOptions::default()));
    }

    #[test]
    fn outdated_lockfiles_are_regenerated_unless_locked() {
        let fixture = git_fixture("outdated-lock", DEP_MANIFEST);
        let lock_path = fixture.root.join("package.lock");
        let v2 = "version = 2\ngenerated_by = \"taro 0.1.0\"\npackage = []\n";
        std::fs::write(&lock_path, v2).expect("v2 lock");
        assert!(!fixture.sync(LOCKED), "--locked cannot rewrite the lock");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().version, 3);
    }

    #[test]
    fn syncs_wait_for_the_package_cache_lock() {
        let fixture = git_fixture("cache-lock", DEP_MANIFEST);
        std::fs::create_dir_all(&fixture.home).expect("cache home");

        // Another process's sync holds the cache.
        let holder = std::fs::File::create(fixture.home.join("package-cache.lock"))
            .expect("cache lock file");
        holder.lock().expect("hold the cache lock");
        let root = fixture.root.clone();
        let sync = std::thread::spawn(move || {
            super::sync_dependencies(root, SyncOptions::default()).is_ok()
        });
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert!(!sync.is_finished(), "a sync must wait for the cache lock");
        drop(holder);
        assert!(sync.join().expect("sync thread"), "the sync succeeds once the lock is free");
    }

    #[test]
    fn resyncing_leaves_installed_sources_in_place() {
        use std::os::unix::fs::MetadataExt;
        let fixture = git_fixture("stable-install", DEP_MANIFEST);
        assert!(fixture.sync(SyncOptions::default()));

        // A build is reading the installed sources. Holding the file open
        // keeps its inode allocated, so a reinstall cannot reuse it.
        let reading = std::fs::File::open(fixture.installed_manifest()).expect("installed sources");
        assert!(fixture.sync(LOCKED));
        assert_eq!(
            std::fs::metadata(fixture.installed_manifest())
                .expect("still installed")
                .ino(),
            reading.metadata().expect("open sources").ino(),
            "a resync must not replace sources that a build may be reading"
        );
    }

    #[test]
    fn damaged_installed_sources_are_replaced_whole() {
        let fixture = git_fixture("damaged-install", DEP_MANIFEST);
        assert!(fixture.sync(SyncOptions::default()));
        let installed = fixture.installed_manifest();
        let original = std::fs::read_to_string(&installed).expect("installed");

        std::fs::write(&installed, "damaged").expect("damage sources");
        assert!(fixture.sync(LOCKED));
        assert_eq!(std::fs::read_to_string(&installed).expect("reinstalled"), original);
        let parent = installed.parent().unwrap().parent().unwrap();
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
