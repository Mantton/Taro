use crate::package::{
    git::{self, RemoteRefs, Route},
    index,
    lockfile::{self, LoadError, LockFile, LockPackage, LockSourceType},
    manifest::{
        DependencyGraph, Manifest, NormalizedManifest, read_declared, PackageIdentifier, RefSpec, ResolvedPackage,
        ResolvedSource, SourceSpec, UnresolvedDependency, ValidatedDependencyGraph, installed_path,
    },
    tree,
    utils::{cache_home, derive_git_url},
};
use compiler::{
    compile::source::{DiskSources, SourceProvider},
    constants::{LOCK_FILE, MANIFEST_FILE},
    error::{CompileResult, ReportedError},
    package::toolchain,
};
use ecow::EcoString;
use petgraph::algo::toposort;
use rustc_hash::{FxHashMap, FxHashSet};
use std::{collections::BTreeMap, path::PathBuf};

/// Serializes syncs that share a package cache: Git fetches in the package
/// store, and installs of package sources.
const CACHE_LOCK_FILE: &str = "package-cache.lock";

/// Takes the package cache lock, waiting for other taro processes, and holds
/// it until the returned file is dropped. Refreshing the index or writing the
/// package store needs it.
pub fn lock_package_cache() -> Result<std::fs::File, String> {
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
            file.lock()
                .map_err(|e| format!("failed to lock package cache '{}': {}", path.display(), e))?;
        }
        Err(std::fs::TryLockError::Error(e)) => {
            return Err(format!(
                "failed to lock package cache '{}': {}",
                path.display(),
                e
            ));
        }
    }
    Ok(file)
}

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

/// Prints a sync diagnostic; tests read back what was printed.
fn report(level: &str, message: &str) {
    eprintln!("{level}: {message}");
    #[cfg(test)]
    tests::REPORTED
        .lock()
        .unwrap_or_else(|poison| poison.into_inner())
        .push(format!("{level}: {message}"));
}

pub fn sync_dependencies(
    root: PathBuf,
    options: SyncOptions,
) -> Result<ValidatedDependencyGraph, ReportedError> {
    sync(root, options, true, None)
}

/// Resolves the package at `root` from scratch, as a fresh consumer would,
/// without reading or writing its lockfile, against `index` as it stands.
pub fn resolve_fresh(
    root: PathBuf,
    index: index::Index,
) -> Result<ValidatedDependencyGraph, ReportedError> {
    let options = SyncOptions {
        update_lock: true,
        ..SyncOptions::default()
    };
    sync(root, options, false, Some(index))
}

fn sync(
    root: PathBuf,
    options: SyncOptions,
    use_lock: bool,
    index: Option<index::Index>,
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
    let loaded = if use_lock {
        lockfile::load(&lock_path)
    } else {
        Ok(None)
    };
    let existing_lock = match loaded {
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
        index,
        installed_tree_hashes: Default::default(),
        warnings: Default::default(),
        cache_lock: None,
        unlocked: Default::default(),
        taro_notes: Default::default(),
    };

    let graph = actor.sync(root)?;
    actor.keep_final_taro_notes();
    actor.emit_warnings();
    if !use_lock {
        return Ok(graph);
    }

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
    /// The package index, once refreshed by this sync.
    index: Option<index::Index>,
    installed_tree_hashes: FxHashMap<RPkg<'arena>, String>,
    warnings: FxHashSet<String>,
    cache_lock: Option<std::fs::File>,
    /// Packages whose locked selection this Taro cannot build, so they
    /// resolve again as if they were not locked.
    unlocked: FxHashSet<EcoString>,
    /// Notes about newer releases this Taro cannot build, by package and the
    /// revision selected instead. Only those for final selections are shown.
    taro_notes: FxHashMap<EcoString, (git2::Oid, String)>,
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
        self.warn_yanked();
        self.cache_package_resolution_map();
        let graph = self.build_dependency_graph()?;
        let graph = self.validate_graph(graph)?;
        Ok(graph)
    }

    fn emit_warnings(&self) {
        let mut warnings: Vec<_> = self.warnings.iter().cloned().collect();
        warnings.sort();
        for warning in warnings {
            report("warning", &warning);
        }
    }

    fn warn_once(&mut self, warning: impl Into<String>) {
        self.warnings.insert(warning.into());
    }

    /// Keeps the notes about skipped releases whose selection survived
    /// resolution; a later pass may have chosen another version.
    fn keep_final_taro_notes(&mut self) {
        let notes = std::mem::take(&mut self.taro_notes);
        for (name, (revision, note)) in notes {
            let selected = self.package_dependencies.keys().any(|selection| {
                selection.package.0 == name
                    && matches!(&selection.source, ResolvedSource::Git { revision: r, .. } if *r == revision)
            });
            if selected {
                self.warn_once(note);
            }
        }
    }
}

/// Reads the manifest of the package at `root`, first checking that this Taro
/// builds it, so a manifest written for a newer Taro reports that rather than
/// what this Taro cannot read. `package` names it in errors; the root's own
/// name is used when it is `None`.
fn read_manifest(root: &std::path::Path, package: Option<&str>) -> Result<Manifest, String> {
    let path = root.join(MANIFEST_FILE);
    let source = DiskSources
        .read_text(&path)
        .map_err(|e| format!("failed to read manifest file {:?}, {}", path, e))?;
    let text = source.text();
    let declared = read_declared(text)
        .map_err(|e| format!("failed to parse manifest file {:?}, {}", path, e))?;
    let name = package
        .map(EcoString::from)
        .or(declared.name)
        .unwrap_or_else(|| root.display().to_string().into());
    toolchain::check(&name, declared.taro.as_ref())?;
    toml::from_str::<Manifest>(text)
        .map_err(|e| format!("failed to parse manifest file {:?}, {}", path, e))
}

impl<'a> Actor<'a> {
    fn load_root_package(&mut self, root_path: PathBuf) -> CompileResult<RPkg<'a>> {
        let root_manifest = read_manifest(&root_path, None).map_err(|e| {
            report("error", &e);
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
                                report("error", &format!("failed to resolve path dependency: {err}"));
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
                        report("error", &format!("failed to resolve git dependency: {}", err));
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
        let manifest = read_manifest(abs, Some(&dependency.package.0))?;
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

        let name = key.package.0.clone();
        let url = self.fetch_url(&key.package)?;
        let lock_hit = if self.options.update_lock || self.unlocked.contains(&name) {
            None
        } else {
            self.lockfile.as_ref().and_then(|lock| {
                lock.find_git_requests(&name, &url, &request_strings)
                    .cloned()
            })
        };

        let mut index_entry = None;
        let (revision, tag, locked_hash, indexed) = if let Some(entry) = lock_hit {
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
            let indexed = entry.source_type == LockSourceType::Index;
            (revision, entry.tag.map(EcoString::from), Some(tree_hash), indexed)
        } else {
            // Under --locked (or CI) a lock miss fails before anything is
            // fetched; the drift check would reject the result anyway.
            if self.options.strict_mode() {
                return Err(format!(
                    "the lockfile has no entry for '{}' that matches its requests; run without --locked (or with --update-lock) to refresh it",
                    name
                ));
            }
            self.lock_cache()?;
            let store = git::open_store(&name)?;
            let version_reqs: Vec<_> = requests
                .iter()
                .filter_map(|request| match &request.refspec {
                    RefSpec::Version(req) => Some(req.clone()),
                    _ => None,
                })
                .collect();
            let published = if version_reqs.is_empty() {
                None
            } else {
                self.index_versions(&key.package)?
            };
            if let Some(listing) = published {
                // Tag, branch and commit requests resolve through Git first;
                // the version is then the highest release published from
                // the commit they agree on.
                let mut fixed: Option<(git2::Oid, String)> = None;
                for request in requests {
                    if matches!(request.refspec, RefSpec::Version(_)) {
                        continue;
                    }
                    let refs = self.remote_refs(&key.package, &store, &url)?;
                    let candidate = select_fixed(refs, &request.refspec).map_err(|err| {
                        format!(
                            "failed to resolve selector '{}' for '{}' from '{}': {}",
                            request.requested, name, git::redact(&url), err
                        )
                    })?;
                    match &fixed {
                        Some((revision, first)) if *revision != candidate.revision => {
                            return Err(format!(
                                "conflicting requests for '{}': '{}' is {}, but '{}' is {}",
                                name, first, revision, request.requested, candidate.revision
                            ));
                        }
                        Some(_) => {}
                        None => fixed = Some((candidate.revision, request.requested.to_string())),
                    }
                }
                let selected =
                    index::select(&listing, &version_reqs, fixed.map(|(revision, _)| revision))
                        .map_err(|e| format!("'{}': {} in the package index", name, e))?;
                let entry = selected.entry.clone();
                match selected.skipped_note(&name) {
                    Some(note) => {
                        self.taro_notes.insert(name.clone(), (entry.revision()?, note));
                    }
                    None => {
                        self.taro_notes.remove(&name);
                    }
                }
                let revision = entry.revision()?;
                // The release tag must still point at the indexed commit, even
                // when the store already has it: this rejects a moved tag, and
                // a commit served from another repository in the same fork
                // network. The fetch checks the tag again.
                match self.remote_refs(&key.package, &store, &url)?.tags.get(&entry.tag) {
                    Some(tagged) if *tagged == revision => {}
                    Some(tagged) => {
                        return Err(format!(
                            "the tag `{}` of '{}' now points at {}, not {} as published in the package index",
                            entry.tag, name, tagged, revision
                        ));
                    }
                    None => {
                        return Err(format!(
                            "'{}' no longer has the tag `{}` that version {} was published from",
                            name, entry.tag, entry.version
                        ));
                    }
                }
                let release_tag = Route::Ref(format!("refs/tags/{}", entry.tag));
                git::fetch_commit(&store, &url, revision, &[release_tag])?;
                let tree_hash = tree::hash_commit(&store, revision)?;
                if tree_hash != entry.tree_hash {
                    return Err(format!(
                        "'{}' {} does not match the package index (its tree hash is '{}', the index says '{}')",
                        name, entry.version, tree_hash, entry.tree_hash
                    ));
                }
                let tag = EcoString::from(entry.tag.as_str());
                index_entry = Some(entry);
                (revision, Some(tag), None, true)
            } else {
                let left_index = !version_reqs.is_empty()
                    && index::indexable(&name)
                    && self.lockfile.as_ref().is_some_and(|lock| {
                        lock.package.iter().any(|entry| {
                            entry.source_type == LockSourceType::Index && entry.name == name.as_str()
                        })
                    });
                if left_index {
                    self.warn_once(format!(
                        "'{}' is no longer in the package index; it now resolves through Git",
                        name
                    ));
                }
                let refs = self.remote_refs(&key.package, &store, &url)?;
                let selection = select_revision(refs, key, &url, requests)?;
                git::fetch_commit(&store, &url, selection.revision, &selection.routes)?;
                (selection.revision, selection.tag.map(EcoString::from), None, false)
            }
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
                format!("'{}' at {} has no {}", git::redact(&url), revision, MANIFEST_FILE)
            })?
        };
        // The Taro version is read before the rest of the manifest, so a
        // manifest written for a newer Taro reports that rather than what this
        // Taro cannot read, and a locked one can still be replaced. An invalid
        // one is an error, never a reason to resolve again.
        let declared = read_declared(&manifest_text)
            .map_err(|e| {
                let mut message =
                    format!("the manifest of '{}' at {} is invalid: {}", name, revision, e);
                if locked_hash.is_some() {
                    message.push_str("; `--update-lock` resolves it again");
                }
                message
            })?
            .taro;
        if let Some(entry) = &index_entry {
            // Compared by meaning: a missing `taro` is 0.1.0 on either side,
            // so lines written before the field existed still match.
            if toolchain::declared(declared.as_ref()) != toolchain::declared(entry.taro()?.as_ref()) {
                return Err(format!(
                    "the Taro version in the manifest of '{}' {} differs from its package index entry",
                    name, entry.version
                ));
            }
        }
        if !toolchain::buildable(declared.as_ref()) {
            // A locked selection this Taro cannot build is a lock miss: the
            // package resolves again, unless the lock may not change.
            if locked_hash.is_some()
                && !self.options.strict_mode()
                && self.unlocked.insert(name.clone())
            {
                return self.resolve_git_group(key, requests);
            }
            toolchain::check(&name, declared.as_ref())?;
        }
        let manifest = toml::from_str::<Manifest>(&manifest_text).map_err(|e| {
            format!("failed to parse the manifest of '{}' at {}: {}", name, revision, e)
        })?;
        if let Some(entry) = &index_entry {
            if manifest.package.version.as_ref() != Some(&entry.version()?) {
                return Err(format!(
                    "the manifest of '{}' at {} is not version {}, as the package index says",
                    name, revision, entry.version
                ));
            }
            let published = index::manifest_dependencies(&manifest).map_err(|e| {
                format!("'{}' {} is not a valid indexed release: {}", name, entry.version, e)
            })?;
            if !index::same_dependencies(&published, &entry.deps) {
                return Err(format!(
                    "the dependencies in the manifest of '{}' {} differ from its package index entry",
                    name, entry.version
                ));
            }
        }
        let manifest = manifest.normalize(&destination, &DiskSources)?;
        if manifest.path != key.package {
            return Err(format!(
                "'{}' at {} is the package '{}', not '{}'",
                git::redact(&url), revision, manifest.path.0, name
            ));
        }

        for request in requests {
            // Published versions never change, so a version requirement on
            // an indexed package is not mutable; Git tags and branches are.
            let published = indexed && matches!(request.refspec, RefSpec::Version(_));
            if request.refspec.is_mutable() && !published {
                self.warn_once(format!(
                    "dependency '{}' uses mutable selector '{}'",
                    key.package.0, request.requested
                ));
            }
        }

        let dependency = self.intern_rdep(ResolvedPackage {
            package: key.package.clone(),
            source: ResolvedSource::Git {
                url,
                revision,
                tag,
                indexed,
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

    /// The remote's refs, listed once per sync.
    fn remote_refs(
        &mut self,
        package: &PackageIdentifier,
        store: &git2::Repository,
        url: &str,
    ) -> Result<&RemoteRefs, String> {
        if !self.remote_refs.contains_key(package) {
            let refs = git::list_remote(store, url)?;
            self.remote_refs.insert(package.clone(), refs);
        }
        Ok(&self.remote_refs[package])
    }

    /// The versions of `package` the index lists, refreshing the index once
    /// per sync. `None` means the package is not indexed and resolves through
    /// Git; that is only concluded after a successful refresh.
    fn index_versions(
        &mut self,
        package: &PackageIdentifier,
    ) -> Result<Option<index::Listing>, String> {
        if !index::indexable(&package.0) {
            return Ok(None);
        }
        if self.index.is_none() {
            self.lock_cache()?;
            let url = index::url();
            let refreshed = index::Index::refresh(&url)
                .map_err(|e| format!("cannot update the package index: {}", e))?;
            self.index = Some(refreshed);
        }
        self.index.as_ref().expect("refreshed above").versions(&package.0)
    }

    /// Warns about selected versions the index marks as yanked. A locked
    /// build reads the local index copy as last fetched, if any, and never
    /// fails or touches the network for this.
    fn warn_yanked(&mut self) {
        let indexed = self.package_dependencies.keys().any(|selection| {
            matches!(selection.source, ResolvedSource::Git { indexed: true, .. })
        });
        if !indexed {
            return;
        }
        let local;
        let index = match &self.index {
            Some(index) => index,
            None => {
                local = index::Index::open_local(&index::url());
                match &local {
                    Some(index) => index,
                    None => return,
                }
            }
        };
        let mut warnings = Vec::new();
        for selection in self.package_dependencies.keys() {
            let ResolvedSource::Git {
                revision,
                indexed: true,
                ..
            } = &selection.source
            else {
                continue;
            };
            let Ok(Some(listing)) = index.versions(&selection.package.0) else {
                continue;
            };
            if let Some(entry) = listing
                .entries
                .iter()
                .find(|entry| entry.yanked && entry.revision().ok() == Some(*revision))
            {
                warnings.push(format!(
                    "'{}' {} is yanked; run with --update-lock to move to a published version",
                    selection.package.0, entry.version
                ));
            }
        }
        for warning in warnings {
            self.warn_once(warning);
        }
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
            report("error", &error);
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
        if self.cache_lock.is_none() {
            self.cache_lock = Some(lock_package_cache()?);
        }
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
                    indexed,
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
                        source_type: if *indexed {
                            LockSourceType::Index
                        } else {
                            LockSourceType::Git
                        },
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
                git::redact(&url),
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
                git::redact(&url),
                err
            )
        })?;
        match &mut selected {
            Some(selection) if selection.revision != candidate.revision => {
                return Err(format!(
                    "conflicting selectors for '{}' from '{}' [{}] resolve to different revisions",
                    key.package.0,
                    git::redact(&url),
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
        format!("no requests collected for '{}' from '{}'", key.package.0, git::redact(&url))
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

    /// Diagnostics `report` printed. Read them through [`GitFixture::sync`],
    /// which holds [`env_lock`].
    pub(super) static REPORTED: Mutex<Vec<String>> = Mutex::new(Vec::new());

    fn env_lock() -> MutexGuard<'static, ()> {
        static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
        LOCK.get_or_init(|| Mutex::new(()))
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
    }

    /// Sets an environment variable until dropped. Hold [`env_lock`] too.
    struct EnvGuard {
        name: &'static str,
        previous: Option<OsString>,
    }

    impl EnvGuard {
        fn set(name: &'static str, value: &Path) -> Self {
            let previous = std::env::var_os(name);
            unsafe { std::env::set_var(name, value) };
            Self { name, previous }
        }
    }

    impl Drop for EnvGuard {
        fn drop(&mut self) {
            if let Some(previous) = self.previous.take() {
                unsafe { std::env::set_var(self.name, previous) };
            } else {
                unsafe { std::env::remove_var(self.name) };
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

    /// A local upstream repository tagged `v1.2.0`, a root package that
    /// fetches it through a `git` transport override, and an empty local
    /// package index.
    struct GitFixture {
        // Dropped in order: the variables are restored before the lock that
        // serializes them is released.
        _guards: Vec<EnvGuard>,
        _env: MutexGuard<'static, ()>,
        _workspace: TempDir,
        package: String,
        home: PathBuf,
        root: PathBuf,
        upstream: PathBuf,
        index: PathBuf,
        revision: Oid,
    }

    fn dep_manifest(package: &str, version: &str) -> String {
        format!("[package]\nname = \"{package}\"\nversion = \"{version}\"\nkind = \"library\"\n")
    }

    const DEP: &str = "github.com/example/dep";

    fn git_fixture(label: &str, dep_manifest: &str) -> GitFixture {
        git_fixture_for(label, DEP, dep_manifest)
    }

    fn git_fixture_for(label: &str, package: &str, dep_manifest: &str) -> GitFixture {
        let env = env_lock();
        let workspace = TempDir::new(label);
        let home = workspace.join("home");
        let root = workspace.join("root");
        let upstream = workspace.join("upstream");
        let index = workspace.join("index");
        std::fs::create_dir_all(&upstream).expect("upstream");
        let repo = Repository::init(&upstream).expect("upstream repo");
        let revision = commit_file(&repo, &upstream, dep_manifest);
        tag(&repo, "v1.2.0", revision);
        write_manifest(
            &root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"{package}\" = {{ version = \"^1.2\", git = \"{}\" }}\n",
                upstream.display()
            ),
        );
        let mut options = git2::RepositoryInitOptions::new();
        options.initial_head("main");
        let index_repo = Repository::init_opts(&index, &options).expect("index repo");
        commit_index(&index_repo, "start the index");
        let guards = vec![
            EnvGuard::set("TARO_CACHE", &home),
            EnvGuard::set("TARO_INDEX", &index),
        ];
        GitFixture {
            _guards: guards,
            _env: env,
            _workspace: workspace,
            package: package.to_string(),
            home,
            root,
            upstream,
            index,
            revision,
        }
    }

    /// Commits the index repository's whole working tree.
    fn commit_index(repo: &Repository, message: &str) -> Oid {
        let mut index = repo.index().expect("index");
        index
            .add_all(["*"], git2::IndexAddOption::DEFAULT, None)
            .expect("add files");
        index.write().expect("write index");
        let tree = repo.find_tree(index.write_tree().expect("tree")).expect("tree");
        let signature = Signature::now("Taro Test", "taro@example.com").expect("signature");
        let parents: Vec<_> = repo
            .head()
            .ok()
            .map(|head| head.peel_to_commit().expect("parent"))
            .into_iter()
            .collect();
        let parents: Vec<_> = parents.iter().collect();
        repo.commit(Some("HEAD"), &signature, &signature, message, &tree, &parents)
            .expect("commit")
    }

    impl GitFixture {
        fn installed_manifest(&self) -> PathBuf {
            self.installed_manifest_at(self.revision)
        }

        fn installed_manifest_at(&self, revision: Oid) -> PathBuf {
            self.home
                .join(PACKAGE_SOURCE)
                .join(format!("{}-{}", self.package, revision))
                .join("package.toml")
        }

        /// Commits `manifest` upstream and tags it `tag`.
        fn release(&self, tag_name: &str, manifest: &str) -> Oid {
            let repo = Repository::open(&self.upstream).expect("upstream");
            let revision = commit_file(&repo, &self.upstream, manifest);
            tag(&repo, tag_name, revision);
            revision
        }

        /// The index line `describe` produces for an upstream release.
        fn describe(&self, tag_name: &str) -> crate::package::index::Entry {
            let repo = Repository::open(&self.upstream).expect("upstream");
            let mut entry =
                crate::package::index::describe(&repo, &self.package, tag_name).expect("describe");
            entry.repo_id = Some(1);
            entry
        }

        /// Replaces the package's index file with `entries`.
        fn publish(&self, entries: &[crate::package::index::Entry]) -> Oid {
            let lines: String = entries
                .iter()
                .map(|entry| serde_json::to_string(entry).expect("json") + "\n")
                .collect();
            self.publish_raw(&lines)
        }

        /// Replaces the package's index file with `text` and returns the
        /// index commit.
        fn publish_raw(&self, text: &str) -> Oid {
            let path = self.index.join(format!("{}.json", self.package));
            std::fs::create_dir_all(path.parent().unwrap()).expect("index dirs");
            std::fs::write(&path, text).expect("index file");
            commit_index(&Repository::open(&self.index).expect("index"), "publish")
        }

        /// Rewrites the root manifest to request the package with
        /// `selector` (through the upstream transport), plus `extra` lines.
        fn require(&self, selector: &str, extra: &str) {
            write_manifest(
                &self.root,
                &format!(
                    "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"{}\" = {{ {selector}, git = \"{}\" }}\n{extra}",
                    self.package,
                    self.upstream.display()
                ),
            );
        }

        fn remove_lock(&self) {
            std::fs::remove_file(self.root.join("package.lock")).expect("remove lock");
        }

        fn unreachable_index(&self) -> EnvGuard {
            EnvGuard::set("TARO_INDEX", &self.root.join("no-such-index"))
        }

        fn locked_revision(&self) -> Option<String> {
            self.lock().package[0].revision.clone()
        }

        fn sync(&self, options: SyncOptions) -> bool {
            self.sync_reporting(options).0
        }

        /// Syncs, returning whether it succeeded and what it reported.
        fn sync_reporting(&self, options: SyncOptions) -> (bool, String) {
            REPORTED.lock().unwrap().clear();
            let ok = super::sync_dependencies(self.root.clone(), options).is_ok();
            let reported = std::mem::take(&mut *REPORTED.lock().unwrap()).join("\n");
            (ok, reported)
        }

        /// Syncs, expecting it to fail with a diagnostic containing `needle`.
        fn sync_fails_with(&self, options: SyncOptions, needle: &str) {
            let (ok, reported) = self.sync_reporting(options);
            assert!(!ok, "sync should fail with '{needle}'");
            assert!(
                reported.contains(needle),
                "expected '{needle}' in:\n{reported}"
            );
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
        let fixture = git_fixture("fresh-sync", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        assert_eq!(lock.version, 3);
        let entry = &lock.package[0];
        assert_eq!(
            entry.source_type,
            lockfile::LockSourceType::Git,
            "unindexed packages resolve through Git"
        );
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
        let fixture = git_fixture("locked-offline", &dep_manifest(DEP, "1.2.0"));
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
        let fixture = git_fixture("cold-locked", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let original = std::fs::read_to_string(fixture.installed_manifest()).expect("installed");

        // A fresh machine: no store and no installs. Upstream moved the tag.
        std::fs::remove_dir_all(&fixture.home).expect("clear the cache");
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let moved = commit_file(&repo, &fixture.upstream, &format!("{}# moved\n", dep_manifest(DEP, "1.2.0")));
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
        let fixture = git_fixture("transitive-transport", &dep_manifest(DEP, "1.2.0"));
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
        let fixture = git_fixture("outdated-lock", &dep_manifest(DEP, "1.2.0"));
        let lock_path = fixture.root.join("package.lock");
        let v2 = "version = 2\ngenerated_by = \"taro 0.1.0\"\npackage = []\n";
        std::fs::write(&lock_path, v2).expect("v2 lock");
        assert!(!fixture.sync(LOCKED), "--locked cannot rewrite the lock");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().version, 3);
    }

    #[test]
    fn syncs_wait_for_the_package_cache_lock() {
        let fixture = git_fixture("cache-lock", &dep_manifest(DEP, "1.2.0"));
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
        let fixture = git_fixture("stable-install", &dep_manifest(DEP, "1.2.0"));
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
        let fixture = git_fixture("damaged-install", &dep_manifest(DEP, "1.2.0"));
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

    // Package index (design section 7).

    #[test]
    fn version_requests_resolve_only_published_releases() {
        let fixture = git_fixture("index-published", &dep_manifest(DEP, "1.2.0"));
        let unpublished = fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        assert!(fixture.sync(SyncOptions::default()));
        let entry = &fixture.lock().package[0];
        assert_eq!(entry.source_type, lockfile::LockSourceType::Index);
        assert_eq!(entry.revision, Some(fixture.revision.to_string()));
        assert_eq!(entry.tag.as_deref(), Some("v1.2.0"));
        assert!(!fixture.installed_manifest_at(unpublished).exists());
        assert!(fixture.sync(LOCKED), "the written lock is current");
    }

    #[test]
    fn yanked_releases_are_not_selected_but_locks_on_them_still_build() {
        let fixture = git_fixture("index-yanked", &dep_manifest(DEP, "1.2.0"));
        let newer = fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        let old = fixture.describe("v1.2.0");
        let mut new = fixture.describe("v1.3.0");
        fixture.publish(&[old.clone(), new.clone()]);
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().package[0].revision, Some(newer.to_string()));

        new.yanked = true;
        fixture.publish(&[old, new]);
        // Locked builds read the local index copy, which has not seen the yank.
        let (ok, reported) = fixture.sync_reporting(LOCKED);
        assert!(ok, "{reported}");
        assert!(!reported.contains("yanked"), "{reported}");
        // Once any sync refreshes the copy, they warn but still build.
        crate::package::index::Index::refresh(&crate::package::index::url()).expect("refresh");
        let (ok, reported) = fixture.sync_reporting(LOCKED);
        assert!(ok, "a yank never breaks a locked build: {reported}");
        assert!(reported.contains("1.3.0 is yanked"), "{reported}");

        std::fs::remove_file(fixture.root.join("package.lock")).expect("remove lock");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().package[0].revision, Some(fixture.revision.to_string()));
    }

    #[test]
    fn indexed_releases_must_match_their_tree_hash() {
        let fixture = git_fixture("index-tree-hash", &dep_manifest(DEP, "1.2.0"));
        let mut entry = fixture.describe("v1.2.0");
        entry.tree_hash = format!("tree1:{}", "0".repeat(64));
        fixture.publish(&[entry]);
        fixture.sync_fails_with(SyncOptions::default(), "does not match the package index");
        assert!(!fixture.installed_manifest().exists());
    }

    #[test]
    fn indexed_releases_are_fetched_only_through_their_tag() {
        let fixture = git_fixture("index-moved-tag", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        // The first sync leaves the indexed commit in the store.
        assert!(fixture.sync(SyncOptions::default()));
        std::fs::remove_file(fixture.root.join("package.lock")).expect("remove lock");
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let moved = commit_file(&repo, &fixture.upstream, &format!("{}# moved\n", dep_manifest(DEP, "1.2.0")));
        tag(&repo, "v1.2.0", moved);
        fixture.sync_fails_with(SyncOptions::default(), "now points at");
    }

    #[test]
    fn indexed_dependencies_must_match_the_manifest() {
        let fixture = git_fixture("index-deps", &dep_manifest(DEP, "1.2.0"));
        let mut entry = fixture.describe("v1.2.0");
        entry.deps.push(crate::package::index::Dependency {
            name: "github.com/example/extra".into(),
            req: "^1".into(),
            alias: "extra".into(),
        });
        fixture.publish(&[entry]);
        fixture.sync_fails_with(SyncOptions::default(), "differ from its package index entry");
    }

    #[test]
    fn exact_selectors_must_agree_with_the_indexed_release() {
        let fixture = git_fixture("index-exact", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        // The root asks for ^1.2 (1.2.0 in the index); a path dependency asks
        // for the tag v1.3.0.
        let other = fixture.root.parent().unwrap().join("other");
        write_manifest(
            &other,
            &format!(
                "[package]\nname = \"github.com/example/other\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = {{ tag = \"v1.3.0\" }}\n"
            ),
        );
        write_manifest(
            &fixture.root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"{DEP}\" = {{ version = \"^1.2\", git = \"{}\" }}\n\"github.com/example/other\" = {{ path = \"../other\" }}\n",
                fixture.upstream.display()
            ),
        );
        fixture.sync_fails_with(SyncOptions::default(), "no published version at");
    }

    #[test]
    fn github_packages_need_the_index_to_resolve_versions() {
        let fixture = git_fixture("index-unreachable", &dep_manifest(DEP, "1.2.0"));
        let _missing = EnvGuard::set("TARO_INDEX", &fixture.root.join("no-such-index"));
        fixture.sync_fails_with(SyncOptions::default(), "cannot update the package index");
    }

    #[test]
    fn other_hosts_resolve_through_git_without_the_index() {
        let package = "gitlab.com/example/dep";
        let fixture = git_fixture_for("index-other-host", package, &dep_manifest(package, "1.2.0"));
        let _missing = EnvGuard::set("TARO_INDEX", &fixture.root.join("no-such-index"));
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().package[0].source_type, lockfile::LockSourceType::Git);
    }

    #[test]
    fn locked_builds_never_open_the_index() {
        let fixture = git_fixture("index-locked", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        assert!(fixture.sync(SyncOptions::default()));
        std::fs::remove_dir_all(fixture.home.join("index")).expect("drop the index copy");
        let _missing = EnvGuard::set("TARO_INDEX", &fixture.root.join("no-such-index"));
        assert!(fixture.sync(LOCKED));
        assert!(fixture.sync(SyncOptions::default()), "a current lock resolves nothing");
    }

    #[test]
    fn rewritten_index_history_is_refused() {
        let fixture = git_fixture("index-rewritten", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        assert!(fixture.sync(SyncOptions::default()));

        let index = Repository::open(&fixture.index).expect("index");
        let head = index.head().unwrap().peel_to_commit().unwrap();
        let signature = Signature::now("Taro Test", "taro@example.com").unwrap();
        let orphan = index
            .commit(None, &signature, &signature, "rewrite", &head.tree().unwrap(), &[])
            .unwrap();
        index.reference("refs/heads/main", orphan, true, "rewrite").unwrap();
        std::fs::remove_file(fixture.root.join("package.lock")).expect("remove lock");
        fixture.sync_fails_with(SyncOptions::default(), "rewrote its history");
    }

    #[test]
    fn describe_validates_the_release() {
        let fixture = git_fixture("describe", &dep_manifest(DEP, "1.2.0"));
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let entry = crate::package::index::describe(&repo, DEP, "v1.2.0").expect("describe");
        assert_eq!(entry.version, "1.2.0");
        assert_eq!(entry.commit, fixture.revision.to_string());
        assert_eq!(entry.tree_hash, super::tree::hash_commit(&repo, fixture.revision).unwrap());
        assert!(entry.deps.is_empty() && !entry.yanked && entry.repo_id.is_none());

        let describe = |tag_name: &str| crate::package::index::describe(&repo, DEP, tag_name);
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.2.0"));
        assert!(describe("v1.3.0").unwrap_err().contains("says it is version 1.2.0"));
        fixture.release("v1.4.0", "[package]\nname = \"github.com/example/dep\"\nkind = \"library\"\n");
        assert!(describe("v1.4.0").unwrap_err().contains("has no `version`"));
        fixture.release("v1.5.0", &dep_manifest("github.com/example/other", "1.5.0"));
        assert!(describe("v1.5.0").unwrap_err().contains("is the package 'github.com/example/other'"));
        fixture.release(
            "v1.6.0",
            &format!("{}\n[require]\n\"github.com/example/io\" = {{ branch = \"main\" }}\n", dep_manifest(DEP, "1.6.0")),
        );
        assert!(describe("v1.6.0").unwrap_err().contains("cannot be published: dependency 'github.com/example/io' is not a plain version requirement"));
        fixture.release(
            "v1.7.0",
            &format!("{}\n[require]\n\"github.com/example/io\" = \"^0.3\"\n", dep_manifest(DEP, "1.7.0")),
        );
        let deps = describe("v1.7.0").unwrap().deps;
        assert_eq!(deps.len(), 1);
        assert_eq!((deps[0].req.as_str(), deps[0].alias.as_str()), ("^0.3", "io"));
        assert!(describe("main").unwrap_err().contains("is not a version"));
        fixture.release(
            "v1.8.0",
            &format!(
                "{}\n[require]\n\"github.com/example/io\" = {{ version = \"^1\", alias = \"x\" }}\n\"github.com/example/fs\" = {{ version = \"^1\", alias = \"x\" }}\n",
                dep_manifest(DEP, "1.8.0")
            ),
        );
        assert!(describe("v1.8.0").unwrap_err().contains("multiple dependencies with name/alias 'x'"));
        fixture.release(
            "v1.9.0",
            &format!(
                "{}\n[require]\n\"github.com/example/io\" = {{ version = \"^1\", alias = \"dep\" }}\n",
                dep_manifest(DEP, "1.9.0")
            ),
        );
        assert!(describe("v1.9.0").unwrap_err().contains("cannot have alias/name matching"));
        fixture.release("v2.0.0+build", &dep_manifest(DEP, "2.0.0+build"));
        assert!(describe("v2.0.0+build").unwrap_err().contains("build metadata"));
    }

    #[test]
    fn exact_selectors_choose_among_the_releases_they_name() {
        let fixture = git_fixture("index-exact-agree", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.publish(&[fixture.describe("v1.2.0"), fixture.describe("v1.3.0")]);
        let other = fixture.root.parent().unwrap().join("other");
        write_manifest(
            &other,
            &format!(
                "[package]\nname = \"github.com/example/other\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = {{ tag = \"v1.2.0\" }}\n"
            ),
        );
        fixture.require(
            "version = \"^1\"",
            "\"github.com/example/other\" = { path = \"../other\" }\n",
        );
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "^1 and v1.2.0 agree on 1.2.0: {reported}");
        let lock = fixture.lock();
        let entry = lock.package.iter().find(|entry| entry.name == DEP).expect("dep");
        assert_eq!(entry.revision, Some(fixture.revision.to_string()));
        assert_eq!(entry.source_type, lockfile::LockSourceType::Index);
    }

    #[test]
    fn empty_index_files_never_fall_back_to_git() {
        let fixture = git_fixture("index-empty-file", &dep_manifest(DEP, "1.2.0"));
        fixture.publish_raw("\n");
        fixture.sync_fails_with(SyncOptions::default(), "no published version satisfies");
    }

    #[test]
    fn index_entries_that_are_not_files_are_errors() {
        let fixture = git_fixture("index-not-a-file", &dep_manifest(DEP, "1.2.0"));
        let path = fixture.index.join(format!("{DEP}.json"));
        std::fs::create_dir_all(&path).expect("directory");
        std::fs::write(path.join("x"), "x").expect("file");
        commit_index(&Repository::open(&fixture.index).unwrap(), "directory");
        fixture.sync_fails_with(SyncOptions::default(), "is not a regular file");
    }

    #[test]
    fn index_parents_that_are_not_directories_are_errors() {
        let fixture = git_fixture("index-parent-file", &dep_manifest(DEP, "1.2.0"));
        std::fs::create_dir_all(fixture.index.join("github.com")).unwrap();
        std::fs::write(fixture.index.join("github.com/example"), "not a directory").unwrap();
        commit_index(&Repository::open(&fixture.index).unwrap(), "parent file");
        fixture.sync_fails_with(SyncOptions::default(), "github.com/example in the package index is not a directory");
        assert!(!fixture.root.join("package.lock").exists());
    }

    #[test]
    fn index_tree_hashes_are_full_digests() {
        let fixture = git_fixture("index-short-hash", &dep_manifest(DEP, "1.2.0"));
        let mut entry = fixture.describe("v1.2.0");
        entry.tree_hash = "tree1:abc".into();
        fixture.publish(&[entry]);
        fixture.sync_fails_with(SyncOptions::default(), "has an invalid tree hash");
    }

    #[test]
    fn index_versions_must_name_their_tag() {
        let fixture = git_fixture("index-version-label", &dep_manifest(DEP, "1.2.0"));
        let mut entry = fixture.describe("v1.2.0");
        entry.version = "2.0.0".into();
        fixture.publish(&[entry]);
        fixture.require("version = \"^2\"", "");
        fixture.sync_fails_with(SyncOptions::default(), "says the tag `v1.2.0` is version 2.0.0");
        assert!(!fixture.root.join("package.lock").exists());
    }

    #[test]
    fn indexed_manifests_must_be_the_published_version() {
        let fixture = git_fixture("index-manifest-version", &dep_manifest(DEP, "1.2.0"));
        // A v1.3.0 tag whose manifest still says 1.2.0, listed as 1.3.0.
        let mislabeled = fixture.release("v1.3.0", &format!("{}# 1.3\n", dep_manifest(DEP, "1.2.0")));
        let repo = Repository::open(&fixture.upstream).unwrap();
        let mut entry = fixture.describe("v1.2.0");
        entry.version = "1.3.0".into();
        entry.tag = "v1.3.0".into();
        entry.commit = mislabeled.to_string();
        entry.tree_hash = super::tree::hash_commit(&repo, mislabeled).unwrap();
        fixture.publish(&[entry]);
        fixture.sync_fails_with(SyncOptions::default(), "is not version 1.3.0");
    }

    #[test]
    fn index_files_list_each_version_once_with_a_repo_id() {
        let fixture = git_fixture("index-duplicates", &dep_manifest(DEP, "1.2.0"));
        let entry = fixture.describe("v1.2.0");
        fixture.publish(&[entry.clone(), entry.clone()]);
        fixture.sync_fails_with(SyncOptions::default(), "lists version 1.2.0 again");
        let mut anonymous = entry;
        anonymous.repo_id = None;
        fixture.publish(&[anonymous]);
        fixture.sync_fails_with(SyncOptions::default(), "has no repo_id");
    }

    #[test]
    fn newer_index_schemas_are_skipped_and_malformed_lines_rejected() {
        let fixture = git_fixture("index-schema", &dep_manifest(DEP, "1.2.0"));
        let line = serde_json::to_string(&fixture.describe("v1.2.0")).unwrap();
        fixture.publish_raw(&format!("{line}\n{{\"schema\":2,\"anything\":[]}}\n"));
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        fixture.remove_lock();
        fixture.publish_raw(&format!("{line}\n{{\"schema\":1,\"version\":\"1.3.0\"}}\n"));
        fixture.sync_fails_with(SyncOptions::default(), "is invalid");
    }

    #[test]
    fn indexed_packages_never_fall_back_to_unpublished_tags() {
        let fixture = git_fixture("index-no-match", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        fixture.require("version = \"^1.3\"", "");
        fixture.sync_fails_with(SyncOptions::default(), "no published version satisfies ^1.3");

        let mut yanked = fixture.describe("v1.2.0");
        yanked.yanked = true;
        fixture.publish(&[yanked]);
        fixture.require("version = \"^1.2\"", "");
        fixture.sync_fails_with(SyncOptions::default(), "no published version satisfies ^1.2");
    }

    #[test]
    fn deleted_release_tags_fail_fresh_resolution() {
        let fixture = git_fixture("index-deleted-tag", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        let repo = Repository::open(&fixture.upstream).unwrap();
        repo.tag_delete("v1.2.0").expect("delete tag");
        fixture.sync_fails_with(SyncOptions::default(), "no longer has the tag `v1.2.0`");
    }

    #[test]
    fn tag_requests_resolve_through_git_without_the_index() {
        let fixture = git_fixture("index-tag-only", &dep_manifest(DEP, "1.2.0"));
        let _missing = fixture.unreachable_index();
        fixture.require("tag = \"v1.2.0\"", "");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().package[0].source_type, lockfile::LockSourceType::Git);
    }

    #[test]
    fn locked_lock_misses_fail_before_refreshing_the_index() {
        let fixture = git_fixture("index-locked-miss", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        assert!(fixture.sync(SyncOptions::default()));
        fixture.require("version = \"^1.1\"", "");
        let _missing = fixture.unreachable_index();
        let (ok, reported) = fixture.sync_reporting(LOCKED);
        assert!(!ok);
        assert!(reported.contains("has no entry for"), "{reported}");
        assert!(!reported.contains("package index"), "{reported}");
    }

    #[test]
    fn failed_index_refreshes_keep_the_accepted_index() {
        let fixture = git_fixture("index-lost-main", &dep_manifest(DEP, "1.2.0"));
        let accepted = fixture.publish(&[fixture.describe("v1.2.0")]);
        assert!(fixture.sync(SyncOptions::default()));

        // The remote stops serving main.
        let index = Repository::open(&fixture.index).unwrap();
        index.branch("trunk", &index.find_commit(accepted).unwrap(), false).unwrap();
        index.set_head("refs/heads/trunk").unwrap();
        index.find_reference("refs/heads/main").unwrap().delete().unwrap();
        fixture.remove_lock();
        fixture.sync_fails_with(SyncOptions::default(), "cannot update the package index");

        let url = crate::package::index::url();
        let copy = Repository::open_bare(
            fixture.home.join("index").join(&blake3::hash(url.as_bytes()).to_hex()[..16]),
        )
        .unwrap();
        assert_eq!(copy.refname_to_id("refs/heads/main").unwrap(), accepted);
    }

    #[test]
    fn lagging_index_mirrors_keep_the_newer_local_copy() {
        let fixture = git_fixture("index-lagging", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        let older = fixture.publish(&[fixture.describe("v1.2.0")]);
        let newer = fixture.publish(&[fixture.describe("v1.2.0"), fixture.describe("v1.3.0")]);
        assert!(fixture.sync(SyncOptions::default()));
        let newer_revision = fixture.locked_revision();
        assert_ne!(newer_revision, Some(fixture.revision.to_string()));

        let index = Repository::open(&fixture.index).unwrap();
        index.reference("refs/heads/main", older, true, "lag").unwrap();
        fixture.remove_lock();
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert_eq!(fixture.locked_revision(), newer_revision, "1.3.0 is still published");
        let _ = newer;
    }

    #[test]
    fn index_refreshes_report_yanks_in_the_lock() {
        let fixture = git_fixture("index-refresh-yank", &dep_manifest(DEP, "1.2.0"));
        let mut entry = fixture.describe("v1.2.0");
        fixture.publish(&[entry.clone()]);
        assert!(fixture.sync(SyncOptions::default()));
        entry.yanked = true;
        fixture.publish(&[entry]);

        // A new, unindexed github.com dependency makes the next sync refresh
        // the index; the locked dep is a lock hit.
        let two = fixture.root.parent().unwrap().join("two");
        std::fs::create_dir_all(&two).unwrap();
        let repo = Repository::init(&two).unwrap();
        let revision = commit_file(&repo, &two, &dep_manifest("github.com/example/two", "1.0.0"));
        tag(&repo, "v1.0.0", revision);
        fixture.require(
            "version = \"^1.2\"",
            &format!("\"github.com/example/two\" = {{ version = \"^1\", git = \"{}\" }}\n", two.display()),
        );
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert!(reported.contains("1.2.0 is yanked"), "{reported}");
    }

    fn dep_manifest_for_taro(package: &str, version: &str, taro: &str) -> String {
        format!("{}taro = \"{taro}\"\n", dep_manifest(package, version))
    }

    #[test]
    fn releases_this_taro_cannot_build_are_skipped_with_a_note() {
        let fixture = git_fixture("taro-skip", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest_for_taro(DEP, "1.3.0", "99.0.0"));
        fixture.publish(&[fixture.describe("v1.2.0"), fixture.describe("v1.3.0")]);
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert_eq!(fixture.locked_revision(), Some(fixture.revision.to_string()));
        assert!(reported.contains("1.3.0 is written for Taro 99.0.0"), "{reported}");

        fixture.remove_lock();
        fixture.require("version = \"^1.3\"", "");
        fixture.sync_fails_with(
            SyncOptions::default(),
            "version 1.3.0 is written for Taro 99.0.0, and no matching version builds",
        );
    }

    #[test]
    fn indexed_taro_versions_must_match_the_manifest() {
        // A line without `taro` says 0.1.0, which this manifest contradicts.
        let fixture = git_fixture(
            "taro-index-mismatch",
            &dep_manifest_for_taro(DEP, "1.2.0", "99.0.0"),
        );
        let mut entry = fixture.describe("v1.2.0");
        entry.taro = None;
        fixture.publish(&[entry]);
        fixture.sync_fails_with(
            SyncOptions::default(),
            "the Taro version in the manifest of 'github.com/example/dep' 1.2.0 differs",
        );
    }

    #[test]
    fn lines_without_a_taro_version_match_manifests_declaring_the_first() {
        // As written by a sync bot from before the field existed.
        let fixture = git_fixture(
            "taro-index-undeclared",
            &dep_manifest_for_taro(DEP, "1.2.0", "0.1.0"),
        );
        let mut entry = fixture.describe("v1.2.0");
        entry.taro = None;
        fixture.publish(&[entry]);
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
    }

    #[test]
    fn manifests_without_a_taro_version_match_lines_declaring_the_first() {
        let fixture = git_fixture("taro-index-undeclared-manifest", &dep_manifest(DEP, "1.2.0"));
        let mut entry = fixture.describe("v1.2.0");
        entry.taro = Some("0.1.0".into());
        fixture.publish(&[entry]);
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
    }

    #[test]
    fn git_selections_this_taro_cannot_build_are_errors() {
        let fixture = git_fixture_for(
            "taro-git",
            "gitlab.com/example/dep",
            &dep_manifest_for_taro("gitlab.com/example/dep", "1.2.0", "99.0.0"),
        );
        fixture.sync_fails_with(SyncOptions::default(), "newer than this Taro");
    }

    #[test]
    fn roots_this_taro_cannot_build_are_errors() {
        let fixture = git_fixture("taro-root", &dep_manifest(DEP, "1.2.0"));
        let manifest = fixture.root.join("package.toml");
        let text = std::fs::read_to_string(&manifest).unwrap();
        std::fs::write(&manifest, text.replace("kind = ", "taro = \"99.0.0\"\nkind = ")).unwrap();
        fixture.sync_fails_with(SyncOptions::default(), "newer than this Taro");
        // Reported even when this Taro cannot read the rest of the manifest.
        let unreadable = text.replace("kind = \"executable\"", "taro = \"99.0.0\"\nkind = \"plugin\"");
        assert_ne!(unreadable, text);
        std::fs::write(&manifest, unreadable).unwrap();
        fixture.sync_fails_with(SyncOptions::default(), "newer than this Taro");
    }

    #[cfg(unix)]
    #[test]
    fn manifests_that_are_not_regular_files_are_rejected() {
        let workspace = TempDir::new("taro-fifo-manifest");
        let status = std::process::Command::new("mkfifo")
            .arg(workspace.join("package.toml"))
            .status()
            .unwrap();
        assert!(status.success());
        // Reading a FIFO with no writer would block forever.
        let (sender, receiver) = std::sync::mpsc::channel();
        let root = workspace.to_path_buf();
        std::thread::spawn(move || {
            let _ = sender.send(super::read_manifest(&root, None).map(|_| ()));
        });
        let result = receiver
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("reading the manifest returned");
        let err = result.unwrap_err();
        assert!(err.contains("expected a regular file"), "{err}");
    }

    #[test]
    fn locked_manifests_with_invalid_taro_versions_are_errors() {
        const LAB: &str = "gitlab.com/example/dep";
        let fixture = git_fixture_for("taro-locked-invalid", LAB, &dep_manifest(LAB, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let invalid = fixture.release("v1.3.0", &dep_manifest_for_taro(LAB, "1.3.0", "99.0.0-beta"));
        let upstream = Repository::open(&fixture.upstream).unwrap();
        let mut lock = fixture.lock();
        let entry = &mut lock.package[0];
        entry.revision = Some(invalid.to_string());
        entry.tree_hash = Some(crate::package::tree::hash_commit(&upstream, invalid).unwrap());
        entry.tag = Some("v1.3.0".into());
        entry.version = Some("1.3.0".into());
        lockfile::write(&fixture.root.join("package.lock"), &lock).unwrap();
        // Not a version this Taro cannot build, which would resolve again,
        // but a manifest no Taro accepts.
        fixture.sync_fails_with(SyncOptions::default(), "must be a release version");
    }

    #[test]
    fn locked_selections_this_taro_cannot_build_resolve_again() {
        let fixture = git_fixture("taro-locked", &dep_manifest(DEP, "1.2.0"));
        let newer = fixture.release("v1.3.0", &dep_manifest_for_taro(DEP, "1.3.0", "99.0.0"));
        fixture.publish(&[fixture.describe("v1.2.0"), fixture.describe("v1.3.0")]);
        assert!(fixture.sync(SyncOptions::default()));
        // A lock that selects the release this Taro cannot build, as one
        // written by a newer Taro would.
        let mut lock = fixture.lock();
        let upstream = Repository::open(&fixture.upstream).unwrap();
        let entry = &mut lock.package[0];
        entry.revision = Some(newer.to_string());
        entry.tree_hash = Some(crate::package::tree::hash_commit(&upstream, newer).unwrap());
        entry.tag = Some("v1.3.0".into());
        entry.version = Some("1.3.0".into());
        lockfile::write(&fixture.root.join("package.lock"), &lock).unwrap();

        fixture.sync_fails_with(LOCKED, "newer than this Taro");
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert_eq!(fixture.locked_revision(), Some(fixture.revision.to_string()));
    }

    #[test]
    fn locked_manifests_from_newer_taros_are_replaced_even_when_unreadable() {
        let fixture = git_fixture("taro-locked-unreadable", &dep_manifest(DEP, "1.2.0"));
        // A newer Taro's manifest this Taro cannot read: an unknown kind.
        let newer = fixture.release(
            "v1.3.0",
            &dep_manifest_for_taro(DEP, "1.3.0", "99.0.0").replace("\"library\"", "\"plugin\""),
        );
        let upstream = Repository::open(&fixture.upstream).unwrap();
        let tree_hash = crate::package::tree::hash_commit(&upstream, newer).unwrap();
        let mut unreadable = fixture.describe("v1.2.0");
        unreadable.version = "1.3.0".into();
        unreadable.tag = "v1.3.0".into();
        unreadable.commit = newer.to_string();
        unreadable.tree_hash = tree_hash.clone();
        unreadable.taro = Some("99.0.0".into());
        fixture.publish(&[fixture.describe("v1.2.0"), unreadable]);
        assert!(fixture.sync(SyncOptions::default()));
        let mut lock = fixture.lock();
        let entry = &mut lock.package[0];
        entry.revision = Some(newer.to_string());
        entry.tree_hash = Some(tree_hash);
        entry.tag = Some("v1.3.0".into());
        entry.version = Some("1.3.0".into());
        lockfile::write(&fixture.root.join("package.lock"), &lock).unwrap();

        fixture.sync_fails_with(LOCKED, "written for Taro 99.0.0, newer than this Taro");
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert_eq!(fixture.locked_revision(), Some(fixture.revision.to_string()));
    }

    #[test]
    fn path_dependencies_this_taro_cannot_build_are_errors() {
        let fixture = git_fixture("taro-path", &dep_manifest(DEP, "1.2.0"));
        let local = fixture.root.parent().unwrap().join("local");
        write_manifest(
            &local,
            &dep_manifest_for_taro("github.com/example/local", "1.0.0", "99.0.0")
                .replace("\"library\"", "\"plugin\""),
        );
        write_manifest(
            &fixture.root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/local\" = {{ path = \"{}\" }}\n",
                local.display()
            ),
        );
        fixture.sync_fails_with(SyncOptions::default(), "newer than this Taro");
    }

    #[test]
    fn fresh_resolution_ignores_and_keeps_the_lockfile() {
        let fixture = git_fixture("taro-fresh", &dep_manifest(DEP, "1.2.0"));
        let newer = fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.publish(&[fixture.describe("v1.2.0"), fixture.describe("v1.3.0")]);
        // A lock on 1.2.0, which a normal build would keep.
        fixture.publish(&[fixture.describe("v1.2.0")]);
        assert!(fixture.sync(SyncOptions::default()));
        fixture.publish(&[fixture.describe("v1.2.0"), fixture.describe("v1.3.0")]);
        let lock_path = fixture.root.join("package.lock");
        let before = std::fs::read_to_string(&lock_path).unwrap();

        let index = crate::package::index::Index::refresh(&crate::package::index::url()).unwrap();
        let Ok(graph) = super::resolve_fresh(fixture.root.clone(), index) else {
            panic!("fresh resolution should succeed");
        };
        let selected: Vec<_> = graph
            .graph
            .node_weights()
            .filter_map(|package| match &package.source {
                super::ResolvedSource::Git { revision, .. } => Some(*revision),
                super::ResolvedSource::Path { .. } => None,
            })
            .collect();
        assert_eq!(selected, vec![newer], "fresh resolution ignores the lock");
        assert_eq!(std::fs::read_to_string(&lock_path).unwrap(), before);
    }

    #[test]
    fn publishing_resolves_the_tagged_release_from_scratch() {
        use crate::command::publish::{Release, resolve_release};
        let fixture = git_fixture("taro-publish-resolve", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        let package = fixture.root.parent().unwrap().join("publisher");
        std::fs::create_dir_all(&package).unwrap();
        let repo = Repository::init(&package).unwrap();
        // Published dependencies are fetched from the URL their name implies,
        // so the release that resolves has none; the failing one fails in the
        // index, before any fetch.
        let release = |require: &str| {
            let manifest = format!(
                "{}{require}",
                dep_manifest_for_taro("github.com/example/publisher", "1.0.0", "0.1.0")
            );
            let commit = commit_file(&repo, &package, &manifest);
            Release {
                version: semver::Version::new(1, 0, 0),
                tag: "v1.0.0".into(),
                commit,
                tree_hash: String::new(),
            }
        };
        // A lockfile in the checkout that names nothing real is never read.
        std::fs::write(package.join("package.lock"), "not a lockfile").unwrap();
        let index = || crate::package::index::Index::refresh(&crate::package::index::url()).unwrap();

        resolve_release(&package, &release(""), index()).expect("resolves");
        let unresolvable = format!("\n[require]\n\"{DEP}\" = \"^2\"\n");
        let err = resolve_release(&package, &release(&unresolvable), index()).unwrap_err();
        assert!(err.contains("does not resolve for a fresh consumer"), "{err}");
        assert_eq!(std::fs::read_to_string(package.join("package.lock")).unwrap(), "not a lockfile");
        let scratch = fixture.home.join("publish");
        assert!(
            std::fs::read_dir(&scratch).map_or(true, |mut entries| entries.next().is_none()),
            "scratch directories are removed"
        );
    }

    #[test]
    fn the_running_taro_is_the_version_taro_reports() {
        let cli = semver::Version::parse(env!("CARGO_PKG_VERSION")).unwrap();
        assert_eq!(
            super::toolchain::running(),
            semver::Version::new(cli.major, cli.minor, cli.patch)
        );
    }

    #[test]
    fn indexed_versions_are_not_mutable_selectors() {
        let fixture = git_fixture("index-not-mutable", &dep_manifest(DEP, "1.2.0"));
        fixture.publish(&[fixture.describe("v1.2.0")]);
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert!(!reported.contains("mutable selector"), "{reported}");
    }

    #[test]
    fn git_tag_versions_are_mutable_selectors() {
        // Tags can move, so a version resolved through them is mutable.
        let package = "gitlab.com/example/dep";
        let git = git_fixture_for("git-mutable", package, &dep_manifest(package, "1.2.0"));
        let (ok, reported) = git.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert!(reported.contains("mutable selector"), "{reported}");
    }
}
