use crate::package::{
    git::{self, RemoteRefs, Route},
    index,
    lines::{self, Line},
    lockfile::{self, LoadError, LockEdge, LockFile, LockPackage, LockSourceType},
    manifest::{
        DependencyGraph, Manifest, NormalizedManifest, PackageIdentifier, RefSpec, ResolvedPackage,
        ResolvedSource, SourceSpec, UnresolvedDependency, ValidatedDependencyGraph, installed_path,
        read_declared,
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
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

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
    lock_file(&home.join(CACHE_LOCK_FILE), "package cache")
}

/// Serializes changes to a project's manifest and lockfile, under its
/// `target` directory.
const PROJECT_LOCK_FILE: &str = "project.lock";

/// Takes the lock on the project at `root`, which dependency commands hold
/// while they edit its manifest and lockfile, and builds while they rewrite
/// its lockfile. Whenever both are needed, it is taken before the package
/// cache lock.
pub fn lock_project(root: &Path) -> Result<std::fs::File, String> {
    let target = root.join("target");
    std::fs::create_dir_all(&target)
        .map_err(|e| format!("failed to create '{}': {}", target.display(), e))?;
    lock_file(&target.join(PROJECT_LOCK_FILE), "project")
}

/// Takes an exclusive lock on the file at `path`, waiting for its holder,
/// until the returned file is dropped. `what` names it in messages.
fn lock_file(path: &Path, what: &str) -> Result<std::fs::File, String> {
    let file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path)
        .map_err(|e| format!("failed to open {what} lock '{}': {}", path.display(), e))?;
    match file.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => {
            eprintln!("Waiting for the {what} lock at '{}'", path.display());
            file.lock()
                .map_err(|e| format!("failed to lock {what} '{}': {}", path.display(), e))?;
        }
        Err(std::fs::TryLockError::Error(e)) => {
            return Err(format!("failed to lock {what} '{}': {}", path.display(), e));
        }
    }
    Ok(file)
}

#[derive(Clone, Copy, Debug, Default)]
pub struct SyncOptions {
    pub locked: bool,
    pub update_lock: bool,
    pub strict_env: bool,
    /// Use only the lockfile and the sources already installed: anything
    /// that would need the network, or the package cache lock, fails.
    pub offline: bool,
}

impl SyncOptions {
    pub fn strict_mode(self) -> bool {
        (self.locked || self.strict_env) && !self.update_lock
    }

    /// How a strict sync's error says to bring the lockfile up to date.
    fn refresh_remedy(self) -> &'static str {
        if self.offline {
            "run `taro build` to update it"
        } else {
            "run without --locked (or with --update-lock) to refresh it"
        }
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
    let root = canonical_root(&root)?;
    let lock_path = root.join(LOCK_FILE);
    // Held while reading both files, so they are never read between a
    // dependency command's two renames, and again from deciding to rewrite
    // the lockfile or report drift until done. It is released while
    // resolving, so builds that agree with the lockfile never wait for one
    // another. An offline sync never takes it: it writes nothing, so it
    // must neither create the lock file nor wait for a dependency command.
    // A read between that command's two renames is read again once the
    // second rename changes the files.
    let mut project_lock = None;
    loop {
        let snapshot = {
            let _reading = match project_lock {
                Some(_) => None,
                None if options.offline => None,
                None => Some(lock_project(&root).map_err(fail)?),
            };
            read_snapshot(&root).map_err(fail)?
        };
        let existing = load_lock(&lock_path, snapshot.lock.as_deref(), options)?;
        if existing.is_none() && options.strict_mode() {
            let message = if options.offline {
                format!(
                    "'{}' has no lockfile; run `taro build` to resolve its dependencies",
                    root.display()
                )
            } else {
                format!(
                    "lockfile '{}' is required in strict mode; run without --locked (or with --update-lock) to create it",
                    lock_path.display()
                )
            };
            report("error", &message);
            return Err(ReportedError);
        }

        let (graph, desired) = resolve(&root, &snapshot.manifest, existing.clone(), options, None)?;
        let lock_changed = existing
            .as_ref()
            .is_none_or(|current| !lockfile::equivalent(current, &desired));
        if !lock_changed {
            return Ok(graph);
        }
        // A dependency command may have replaced both files since they were
        // read: under the project lock, resolve again unless they still hold
        // what this resolution read.
        if project_lock.is_none() && !options.offline {
            project_lock = Some(lock_project(&root).map_err(fail)?);
            if read_snapshot(&root).map_err(fail)? != snapshot {
                continue;
            }
        }

        if options.strict_mode() {
            let changes = existing
                .as_ref()
                .map(|current| drift_edges(current, &desired))
                .unwrap_or_default();
            let changes = if changes.is_empty() {
                String::new()
            } else {
                format!(
                    " ({})",
                    changes.into_iter().take(3).collect::<Vec<_>>().join("; ")
                )
            };
            let remedy = options.refresh_remedy();
            report(
                "error",
                &format!(
                    "lockfile '{}' is out of date{changes}; {remedy}",
                    lock_path.display()
                ),
            );
            return Err(ReportedError);
        }

        lockfile::write(&lock_path, &desired).map_err(fail)?;
        eprintln!(
            "warning: updated dependency lockfile at '{}'",
            lock_path.display()
        );
        return Ok(graph);
    }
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
    let root = canonical_root(&root)?;
    let snapshot = read_snapshot(&root).map_err(fail)?;
    resolve(&root, &snapshot.manifest, None, options, Some(index)).map(|(graph, _)| graph)
}

/// What a dependency command drops from the lockfile before resolving.
pub enum Update {
    Nothing,
    /// Every entry, as `--update-lock` does.
    All,
    /// These packages' entries and every edge into them.
    Packages(FxHashSet<String>),
}

/// Resolves `manifest`, the root manifest a dependency command proposes for
/// the project at `root`, against its lockfile after `update`. The command
/// holds the project lock and writes nothing when this fails. Returns the
/// lockfile as it was, and the one to write.
pub fn resolve_proposal(
    root: &Path,
    manifest: &str,
    update: Update,
) -> Result<(Option<LockFile>, LockFile), ReportedError> {
    let lock_path = root.join(LOCK_FILE);
    // Dependency commands always may change the lockfile, in CI too.
    let options = SyncOptions {
        update_lock: matches!(update, Update::All),
        ..SyncOptions::default()
    };
    let text = read_lock_text(&lock_path).map_err(fail)?;
    let old = load_lock(&lock_path, text.as_deref(), options)?;
    let mut lock = old.clone();
    let unlocked = match (&update, &mut lock) {
        (Update::Packages(names), Some(lock)) => unlock_packages(lock, names),
        _ => FxHashSet::default(),
    };
    let (_, new) = resolve_with(root, manifest, lock, options, None, unlocked)?;
    Ok((old, new))
}

/// Removes every edge into the packages named `names` from `lock`, and
/// returns their nodes, which resolution then treats as unlocked: they
/// neither hold lines nor win the locked-revision preference. Their own
/// edges stay, so a node selected again replays its dependencies.
fn unlock_packages(lock: &mut LockFile, names: &FxHashSet<String>) -> FxHashSet<String> {
    let nodes: FxHashSet<String> = lock
        .package
        .iter()
        .filter(|entry| names.contains(&entry.name))
        .map(|entry| entry.node.clone())
        .collect();
    lock.root.deps.retain(|_, edge| !nodes.contains(&edge.node));
    for entry in &mut lock.package {
        entry.deps.retain(|_, edge| !nodes.contains(&edge.node));
    }
    nodes
}

/// The newest release of `name` from `url` that resolution could select: a
/// buildable, non-yanked index line or an unambiguous SemVer tag, preferring
/// stable releases to pre-releases.
pub fn newest_release(name: &str, url: &str) -> Result<Option<semver::Version>, String> {
    let arena = Arenas {
        unresolved: Default::default(),
        resolved: Default::default(),
    };
    let mut actor = Actor::new(&arena, SyncOptions::default(), None, None, None);
    // Listing a Git remote opens (or creates) the package store.
    actor.lock_cache()?;
    let releases = actor.releases(&PackageIdentifier(name.into()), url)?;
    actor.emit_warnings();
    Ok(releases
        .candidates
        .iter()
        .filter(|release| release.ambiguous.is_none())
        .map(|release| &release.candidate.version)
        .max_by_key(|version| (version.pre.is_empty(), *version))
        .cloned())
}

fn fail(message: String) -> ReportedError {
    eprintln!("error: {message}");
    ReportedError
}

fn canonical_root(root: &Path) -> Result<PathBuf, ReportedError> {
    std::fs::canonicalize(root).map_err(|e| {
        eprintln!(
            "error: failed to canonicalize root path '{}': {}",
            root.display(),
            e
        );
        ReportedError
    })
}

/// The root manifest and lockfile as a resolution read them.
#[derive(PartialEq)]
struct Snapshot {
    manifest: String,
    lock: Option<String>,
}

fn read_snapshot(root: &Path) -> Result<Snapshot, String> {
    let path = root.join(MANIFEST_FILE);
    let manifest = DiskSources
        .read_text(&path)
        .map_err(|e| format!("failed to read manifest file {:?}, {}", path, e))?
        .text()
        .to_string();
    let lock = read_lock_text(&root.join(LOCK_FILE))?;
    Ok(Snapshot { manifest, lock })
}

fn read_lock_text(path: &Path) -> Result<Option<String>, String> {
    lockfile::read_text(path)
}

/// Parses the lockfile text read from `path`. One from an older taro is
/// regenerated, except in strict mode.
fn load_lock(
    path: &Path,
    text: Option<&str>,
    options: SyncOptions,
) -> Result<Option<LockFile>, ReportedError> {
    let Some(text) = text else {
        return Ok(None);
    };
    match lockfile::parse(path, text) {
        Ok(lock) => Ok(Some(lock)),
        Err(LoadError::Outdated(version)) if !options.strict_mode() => {
            eprintln!(
                "warning: regenerating lockfile '{}' (version {} is no longer supported)",
                path.display(),
                version
            );
            Ok(None)
        }
        Err(error @ LoadError::Outdated(_)) => {
            eprintln!(
                "error: lockfile '{}': {}; run with --update-lock to regenerate it",
                path.display(),
                error
            );
            Err(ReportedError)
        }
        Err(error) => {
            eprintln!("error: {}", error);
            Err(ReportedError)
        }
    }
}

/// Resolves the package at `root`, whose manifest reads `manifest`, against
/// `lock`, returning the graph and the lockfile recording it. The package
/// cache lock, if taken, is released on return.
fn resolve(
    root: &Path,
    manifest: &str,
    lock: Option<LockFile>,
    options: SyncOptions,
    index: Option<index::Index>,
) -> Result<(ValidatedDependencyGraph, LockFile), ReportedError> {
    resolve_with(root, manifest, lock, options, index, FxHashSet::default())
}

/// [`resolve`], ignoring the lock entries of the nodes in `unlocked`.
fn resolve_with(
    root: &Path,
    manifest: &str,
    lock: Option<LockFile>,
    options: SyncOptions,
    index: Option<index::Index>,
    unlocked: FxHashSet<String>,
) -> Result<(ValidatedDependencyGraph, LockFile), ReportedError> {
    let arena = Arenas {
        unresolved: Default::default(),
        resolved: Default::default(),
    };
    let mut actor = Actor::new(&arena, options, lock, index, Some(manifest.to_string()));
    actor.unlocked = unlocked;
    let graph = actor.sync(root.to_path_buf())?;
    actor.keep_final_taro_notes();
    actor.emit_warnings();
    let lock = actor.build_lockfile().map_err(|e| {
        eprintln!("error: failed to build lockfile: {}", e);
        ReportedError
    })?;
    Ok((graph, lock))
}

struct Actor<'arena> {
    arenas: &'arena Arenas,
    options: SyncOptions,
    lockfile: Option<LockFile>,
    /// The root manifest's text, as the caller read (or proposes) it.
    root_manifest: Option<String>,
    root_package: Option<RPkg<'arena>>,

    /// Each parent's selections by alias, once resolution settles.
    edges: Edges<'arena>,
    /// The requests each selection satisfies.
    group_requests: FxHashMap<RPkg<'arena>, Vec<String>>,
    /// Revisions already fetched and checked, by how they were chosen.
    materialized: FxHashMap<MaterializeKey, RPkg<'arena>>,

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
    unlocked: FxHashSet<String>,
    /// Notes about newer releases this Taro cannot build, by package and the
    /// revision selected instead. Only those for final selections are shown.
    taro_notes: FxHashMap<(EcoString, git2::Oid), String>,
}

struct Arenas {
    unresolved: internment::Arena<UnresolvedDependency>,
    resolved: internment::Arena<ResolvedPackage>,
}

type UPkg<'a> = internment::ArenaIntern<'a, UnresolvedDependency>;
type RPkg<'a> = internment::ArenaIntern<'a, ResolvedPackage>;

/// Each parent's resolved dependencies, by alias.
type Edges<'a> = FxHashMap<(RPkg<'a>, EcoString), RPkg<'a>>;

#[derive(Default)]
struct Pass<'a> {
    edges: Edges<'a>,
    conflicts: Vec<String>,
    /// The requests each selection satisfies, for the lockfile.
    group_requests: FxHashMap<RPkg<'a>, Vec<String>>,
}

struct PendingRequest<'a> {
    parent: RPkg<'a>,
    alias: EcoString,
    udep: UPkg<'a>,
}

/// What a package may be selected from.
#[derive(Default)]
struct Releases {
    candidates: Vec<Release>,
    /// The index listing, for an indexed package.
    listing: Option<index::Listing>,
}

impl Releases {
    /// The release `revision` is, when it is one of version `version`: a
    /// buildable, non-yanked index line, or an unambiguous SemVer tag.
    fn release_of(
        &self,
        revision: git2::Oid,
        version: Option<&semver::Version>,
    ) -> Option<&Release> {
        let version = version?;
        self.candidates.iter().find(|release| {
            release.candidate.revision == revision
                && release.candidate.version == *version
                && release.ambiguous.is_none()
        })
    }
}

struct Release {
    candidate: lines::Candidate,
    tag: String,
    /// The index line, for an indexed package.
    entry: Option<index::Entry>,
    /// Why this version cannot be selected, when its tags disagree.
    ambiguous: Option<String>,
}

/// How a fixed selection was found.
#[derive(Clone, Default)]
struct FixedInfo {
    /// The tag requested, if the selector is one.
    tag: Option<String>,
    routes: Vec<Route>,
    /// The release the commit is, when it is one.
    release: Option<ReleaseInfo>,
}

/// A release, as recorded for a fixed selection placed as one.
#[derive(Clone)]
struct ReleaseInfo {
    tag: String,
    /// The index line, for an indexed release.
    entry: Option<index::Entry>,
    version: semver::Version,
}

/// Records how a fixed selection of `revision` was found, merged with other
/// selectors of the same commit so the result never depends on visit order:
/// every route is kept, and the least tag selector is recorded.
fn merge_fixed(
    fixed_info: &mut FxHashMap<git2::Oid, FixedInfo>,
    revision: git2::Oid,
    info: FixedInfo,
) {
    let Some(existing) = fixed_info.get_mut(&revision) else {
        fixed_info.insert(revision, info);
        return;
    };
    existing.tag = match (existing.tag.take(), info.tag) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
    for route in info.routes {
        let known = existing.routes.iter().any(|known| match (known, &route) {
            (Route::Commit, Route::Commit) => true,
            (Route::Ref(a), Route::Ref(b)) => a == b,
            _ => false,
        });
        if !known {
            existing.routes.push(route);
        }
    }
}

impl From<&Release> for ReleaseInfo {
    fn from(release: &Release) -> Self {
        ReleaseInfo {
            tag: release.tag.clone(),
            entry: release.entry.clone(),
            version: release.candidate.version.clone(),
        }
    }
}

/// What a materialized selection was checked against: a cached selection is
/// reused only for the same expectations.
type MaterializeKey = (
    EcoString,
    git2::Oid,
    Option<String>,
    bool,
    Option<String>,
    Option<semver::Version>,
    Option<Option<semver::Version>>,
);

/// A revision chosen for one line, before it is fetched and checked.
struct Chosen {
    revision: git2::Oid,
    tag: Option<String>,
    indexed: bool,
    /// The index line it must match.
    index_entry: Option<index::Entry>,
    /// Set for a locked revision, which is installed and verified instead.
    locked_hash: Option<String>,
    routes: Vec<Route>,
    /// For a release, the version its manifest must declare.
    release_version: Option<semver::Version>,
    /// For a locked selection, its lock node and the version the lock
    /// recorded, which its manifest must still declare.
    locked: Option<(String, Option<semver::Version>)>,
}

/// A pass's edges in a stable form, to recognise a state seen before.
fn state_key(edges: &Edges<'_>) -> Vec<(String, String, String)> {
    // The whole selection, not its identifier: two selections of one
    // commit (through a branch, and as a release) are different states.
    let id = |package: &ResolvedPackage| format!("{package:?}");
    let mut key: Vec<_> = edges
        .iter()
        .map(|((parent, alias), selection)| (id(parent), alias.to_string(), id(selection)))
        .collect();
    key.sort();
    key
}

/// The dependency edges that differ between `old` and `new`, naming each
/// parent and target with its version, for drift messages.
pub(crate) fn drift_edges(old: &LockFile, new: &LockFile) -> Vec<String> {
    fn label(lock: &LockFile, node: &str) -> String {
        lock.package
            .iter()
            .find(|entry| entry.node == node)
            .map_or_else(
                || node.to_string(),
                |entry| match &entry.version {
                    Some(version) => format!("{} {}", entry.name, version),
                    None => entry.name.clone(),
                },
            )
    }
    fn edges(lock: &LockFile) -> BTreeMap<(String, String), (String, String)> {
        let mut out = BTreeMap::new();
        for (alias, edge) in &lock.root.deps {
            out.insert(
                ("the root".to_string(), alias.clone()),
                (label(lock, &edge.node), edge.request.clone()),
            );
        }
        for entry in &lock.package {
            let parent = format!("'{}'", label(lock, &entry.node));
            for (alias, edge) in &entry.deps {
                out.insert(
                    (parent.clone(), alias.clone()),
                    (label(lock, &edge.node), edge.request.clone()),
                );
            }
        }
        out
    }
    let (old, new) = (edges(old), edges(new));
    let keys: std::collections::BTreeSet<_> = old.keys().chain(new.keys()).collect();
    keys.into_iter()
        .filter(|key| old.get(*key) != new.get(*key))
        .map(|(parent, alias)| {
            let key = (parent.clone(), alias.clone());
            let change = match (old.get(&key), new.get(&key)) {
                (Some((target, request)), Some((now, now_request))) => {
                    format!("locked {target} through {request}, now {now} through {now_request}")
                }
                (None, Some((now, request))) => format!("new, {now} through {request}"),
                (Some((target, request)), None) => {
                    format!("locked {target} through {request}, no longer required")
                }
                (None, None) => unreachable!("the key comes from one of the locks"),
            };
            format!("{parent}'s '{alias}': {change}")
        })
        .collect()
}

/// A full 40-digit lowercase commit ID, as this Taro writes: `Oid::from_str`
/// would pad a shortened one.
fn valid_revision(revision: &str) -> bool {
    revision.len() == 40
        && revision
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Whether `hash` is a tree hash this Taro writes: a lock entry with any
/// other hash cannot be verified, so it never replays.
fn valid_tree_hash(hash: &str) -> bool {
    hash.strip_prefix(tree::SCHEME)
        .and_then(|rest| rest.strip_prefix(':'))
        .is_some_and(|hex| {
            hex.len() == 64
                && hex
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        })
}

/// The SemVer requests `placement` put on `line`.
fn release_reqs(
    placement: &lines::Placement<usize>,
    pending: &[PendingRequest<'_>],
    line: Line,
) -> Vec<semver::VersionReq> {
    placement
        .requests
        .iter()
        .filter(|(_, placed)| placed.as_ref().ok() == Some(&line))
        .filter_map(|(index, _)| match &pending[*index].udep.source {
            SourceSpec::Git {
                refspec: RefSpec::Version(req),
                ..
            } => Some(req.clone()),
            _ => None,
        })
        .collect()
}

/// A note about the newest release on `line` satisfying `reqs`, when it is
/// newer than `chosen` and this Taro cannot build it.
fn newer_unbuildable(
    listing: &index::Listing,
    reqs: &[semver::VersionReq],
    line: Line,
    chosen: &semver::Version,
    package: &str,
) -> Option<String> {
    let newest = listing
        .entries
        .iter()
        .filter(|entry| !entry.yanked)
        .filter_map(|entry| Some((entry.version().ok()?, entry)))
        .filter(|(version, _)| {
            Line::of(version) == line && reqs.iter().all(|req| req.matches(version))
        })
        .max_by(|(a, _), (b, _)| a.cmp_precedence(b))?;
    if newest.1.buildable() || newest.0.cmp_precedence(chosen).is_le() {
        return None;
    }
    Some(format!(
        "'{package}' {} is written for Taro {}, which this Taro ({}) cannot build; using {}",
        newest.1.version,
        newest
            .1
            .taro
            .clone()
            .unwrap_or_else(|| toolchain::UNDECLARED.to_string()),
        toolchain::running(),
        chosen
    ))
}

/// The `version` a manifest declares, read without the rest of it.
fn manifest_version(text: &str) -> Result<Option<semver::Version>, String> {
    let value = toml::from_str::<toml::Value>(text).map_err(|e| e.to_string())?;
    match value
        .get("package")
        .and_then(|package| package.get("version"))
    {
        None => Ok(None),
        Some(version) => {
            let text = version.as_str().ok_or("`version` is not a string")?;
            semver::Version::parse(text)
                .map(Some)
                .map_err(|e| format!("`version` is invalid: {e}"))
        }
    }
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
    fn new(
        arenas: &'a Arenas,
        options: SyncOptions,
        lockfile: Option<LockFile>,
        index: Option<index::Index>,
        root_manifest: Option<String>,
    ) -> Self {
        Actor {
            arenas,
            options,
            lockfile,
            root_manifest,
            root_package: None,
            edges: Default::default(),
            group_requests: Default::default(),
            materialized: Default::default(),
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
        }
    }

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
        for ((name, revision), note) in notes {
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
    parse_manifest(root, source.text(), package)
}

/// [`read_manifest`] for the manifest text `text` of the package at `root`.
fn parse_manifest(
    root: &std::path::Path,
    text: &str,
    package: Option<&str>,
) -> Result<Manifest, String> {
    let path = root.join(MANIFEST_FILE);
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
        let root_manifest = match &self.root_manifest {
            Some(text) => parse_manifest(&root_path, text, None),
            None => read_manifest(&root_path, None),
        };
        let root_manifest = root_manifest.map_err(|e| {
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
            version: root_manifest.version.clone(),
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

    /// Resolves the graph in passes over the previous pass's selections, so
    /// results never depend on the order packages are visited, until the
    /// selections and every parent's edges stop changing.
    fn resolve_package_selections(&mut self, root_package: RPkg<'a>) -> CompileResult<()> {
        let fail = |message: String| {
            report("error", &message);
            ReportedError
        };
        let mut edges = Edges::default();
        let mut seen = FxHashSet::default();
        for _ in 0..64 {
            let pass = self.resolution_pass(root_package, &edges).map_err(fail)?;
            if pass.edges == edges {
                if !pass.conflicts.is_empty() {
                    for conflict in &pass.conflicts {
                        report("error", conflict);
                    }
                    return Err(ReportedError);
                }
                self.edges = pass.edges;
                self.group_requests = pass.group_requests;
                return Ok(());
            }
            if !seen.insert(state_key(&pass.edges)) {
                let mut names: Vec<_> = pass
                    .edges
                    .values()
                    .map(|selection| selection.package.0.to_string())
                    .collect();
                names.sort();
                names.dedup();
                return Err(fail(format!(
                    "dependency resolution keeps changing its selections of {}; pin one of them with an exact version",
                    names.join(", ")
                )));
            }
            edges = pass.edges;
        }
        Err(fail("dependency resolution did not settle".into()))
    }

    /// One pass: collects every request reachable from the root through the
    /// previous pass's `edges`, then places each package's requests on lines.
    fn resolution_pass(
        &mut self,
        root: RPkg<'a>,
        snapshot: &Edges<'a>,
    ) -> Result<Pass<'a>, String> {
        self.package_dependencies.clear();
        let mut pass = Pass::default();
        let mut requests = BTreeMap::<PackageIdentifier, Vec<PendingRequest<'a>>>::new();
        let mut paths = FxHashMap::<PackageIdentifier, RPkg<'a>>::default();
        let mut pending = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(package) = pending.pop() {
            if !seen.insert(package) {
                continue;
            }
            let manifest = self
                .package_manifests
                .get(&package)
                .ok_or_else(|| {
                    format!(
                        "internal resolver missing manifest for '{}'",
                        package.package.0
                    )
                })?
                .clone();
            let is_root = package == root;
            let mut dependencies: Vec<_> = manifest.dependencies.into_iter().collect();
            dependencies.sort_by(|(a, _), (b, _)| a.cmp(b));
            let mut deps_for_package = Vec::new();
            for (alias, dependency) in dependencies {
                if dependency.package == manifest.path {
                    return Err(format!(
                        "'{}' requires its own package name as '{}'",
                        manifest.path.0, alias
                    ));
                }
                let udep = self.intern_udep(dependency);
                deps_for_package.push((alias.clone(), udep));
                match &udep.source {
                    SourceSpec::Path { .. } => {
                        if !is_root {
                            return Err(format!(
                                "dependency '{}' declares a transitive path dependency ('{}'), but path dependencies are only allowed in the root manifest",
                                manifest.path.0, udep.package.0
                            ));
                        }
                        let selection = self
                            .resolve_path_dependency(udep)
                            .map_err(|e| format!("failed to resolve path dependency: {e}"))?;
                        paths.insert(udep.package.clone(), selection);
                        pass.edges.insert((package, alias), selection);
                        pending.push(selection);
                    }
                    SourceSpec::Git { transport, .. } => {
                        if let Some(transport) = transport {
                            if !is_root {
                                return Err(format!(
                                    "dependency '{}' sets `git` for '{}', but only the root manifest may choose where a package is fetched from",
                                    manifest.path.0, udep.package.0
                                ));
                            }
                            self.transports
                                .insert(udep.package.clone(), transport.clone());
                        }
                        if let Some(selection) = snapshot.get(&(package, alias.clone())) {
                            pending.push(*selection);
                        }
                        requests
                            .entry(udep.package.clone())
                            .or_default()
                            .push(PendingRequest {
                                parent: package,
                                alias,
                                udep,
                            });
                    }
                }
            }
            self.package_dependencies.insert(package, deps_for_package);
        }

        // The root is a path copy of its own package: a request for it on
        // its line selects the root (a cycle), never a second copy.
        paths.entry(root.package.clone()).or_insert(root);
        for (name, requests) in requests {
            let path = paths.get(&name).copied();
            self.place_package(&name, &requests, path, &mut pass)
                .map_err(|e| format!("failed to resolve git dependency: {e}"))?;
        }
        Ok(pass)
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
        if manifest.path != dependency.package {
            return Err(format!(
                "'{}' is the package '{}', not '{}'",
                abs.display(),
                manifest.path.0,
                dependency.package.0
            ));
        }
        let dependency = self.intern_rdep(ResolvedPackage {
            package: dependency.package.clone(),
            version: manifest.version.clone(),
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

    /// The previous lock's selections of `name` from `url`, unless the lock
    /// may not be used for it.
    fn locked_entries(&self, name: &str, url: &str) -> Vec<LockPackage> {
        if self.options.update_lock {
            return Vec::new();
        }
        let Some(lock) = &self.lockfile else {
            return Vec::new();
        };
        lock.package
            .iter()
            .filter(|entry| {
                matches!(
                    entry.source_type,
                    LockSourceType::Git | LockSourceType::Index
                ) && entry.name == name
                    && entry.url.as_deref() == Some(url)
                    // An entry without a tree hash cannot be installed
                    // offline, so it never replays (9).
                    && entry.tree_hash.as_deref().is_some_and(valid_tree_hash)
                    && !self.unlocked.contains(&entry.node)
            })
            .cloned()
            .collect()
    }

    /// The previous lock's edge for `request`, unless the lock may not be
    /// used.
    fn lock_edge(&self, request: &PendingRequest<'a>) -> Option<&LockEdge> {
        if self.options.update_lock {
            return None;
        }
        let lock = self.lockfile.as_ref()?;
        let root = self.root_package?;
        let edges = if request.parent == root {
            &lock.root.deps
        } else {
            let node = lockfile::node_from_resolved(&request.parent, &root.path().ok()?).ok()?;
            &lock.package.iter().find(|entry| entry.node == node)?.deps
        };
        edges.get(request.alias.as_str())
    }

    /// Whether `request`'s lock edge selects the root's path dependency
    /// `path`, which still accepts it.
    fn replays_to_path(&self, request: &PendingRequest<'a>, path: RPkg<'a>) -> bool {
        let (Some(edge), Some(root)) = (self.lock_edge(request), self.root_package) else {
            return false;
        };
        let Ok(root_path) = root.path() else {
            return false;
        };
        let SourceSpec::Git {
            refspec: RefSpec::Version(req),
            ..
        } = &request.udep.source
        else {
            // A fixed selector conflicts with the override.
            return false;
        };
        lockfile::node_from_resolved(&path, &root_path).is_ok_and(|node| node == edge.node)
            && path
                .version
                .as_ref()
                .is_none_or(|version| req.matches(version))
    }

    /// Whether the manifest of a locked selection declares another version
    /// than the lock records, read from its install after verifying (and if
    /// need be fetching) it against the lock's tree hash, as a locked build
    /// would. One that cannot be installed is not known to be stale.
    fn locked_version_is_stale(
        &mut self,
        package: &str,
        url: &str,
        entry: &LockPackage,
        locked: &lines::Locked,
    ) -> bool {
        let Some(tree_hash) = entry.tree_hash.as_deref() else {
            return false;
        };
        if self
            .ensure_locked_install(
                package,
                url,
                locked.revision,
                entry.tag.as_deref(),
                tree_hash,
            )
            .is_err()
        {
            return false;
        }
        installed_path(package, locked.revision)
            .ok()
            .and_then(|path| std::fs::read_to_string(path.join(MANIFEST_FILE)).ok())
            .and_then(|text| manifest_version(&text).ok())
            .is_some_and(|version| version != locked.version)
    }

    /// The entry in `locked` that `request`'s lock edge still selects.
    fn replay(&self, request: &PendingRequest<'a>, locked: &[LockPackage]) -> Option<usize> {
        let edge = self.lock_edge(request)?;
        let index = locked.iter().position(|entry| entry.node == edge.node)?;
        let entry = &locked[index];
        let SourceSpec::Git { refspec, .. } = &request.udep.source else {
            return None;
        };
        let holds = match refspec {
            RefSpec::Version(req) => {
                let version = semver::Version::parse(entry.version.as_deref()?).ok()?;
                let release = entry.source_type == LockSourceType::Index
                    || (entry
                        .requests
                        .iter()
                        .any(|locked| locked.starts_with("version:"))
                        && entry
                            .tag
                            .as_deref()
                            .and_then(git::parse_tag_version)
                            .as_ref()
                            == Some(&version));
                release && req.matches(&version)
            }
            RefSpec::Commit(commit) => {
                edge.request == refspec.request_string().as_str()
                    && entry
                        .revision
                        .as_deref()
                        .and_then(|r| git2::Oid::from_str(r).ok())
                        == git2::Oid::from_str(commit).ok()
            }
            fixed => edge.request == fixed.request_string().as_str(),
        };
        holds.then_some(index)
    }

    /// Places every request for `name` on a line, resolves each line to one
    /// selection, and records the results in `pass`.
    fn place_package(
        &mut self,
        name: &PackageIdentifier,
        pending: &[PendingRequest<'a>],
        path: Option<RPkg<'a>>,
        pass: &mut Pass<'a>,
    ) -> Result<(), String> {
        let package = name.0.clone();
        let url = self.fetch_url(name)?;
        let path_version = path.map(|path| path.version.clone());
        let covered = |line: Line| match &path_version {
            Some(None) => true,
            Some(Some(version)) => Line::of(version) == line,
            None => false,
        };
        let locked_entries = self.locked_entries(&package, &url);
        let locked: Vec<lines::Locked> = locked_entries
            .iter()
            .filter_map(|entry| {
                Some(lines::Locked {
                    revision: git2::Oid::from_str(
                        entry.revision.as_deref().filter(|r| valid_revision(r))?,
                    )
                    .ok()?,
                    version: entry
                        .version
                        .as_deref()
                        .and_then(|v| semver::Version::parse(v).ok()),
                })
            })
            .collect();
        // Entries whose revision did not parse are never replayed.
        let locked_entries: Vec<LockPackage> = locked_entries
            .into_iter()
            .filter(|entry| {
                entry
                    .revision
                    .as_deref()
                    .is_some_and(|r| valid_revision(r) && git2::Oid::from_str(r).is_ok())
            })
            .collect();

        // Lock replay: each line holds at most one locked revision.
        let mut replayed: Vec<Option<usize>> = pending
            .iter()
            .map(|request| {
                self.replay(request, &locked_entries)
                    .filter(|&entry| !covered(Line::of_optional(locked[entry].version.as_ref())))
            })
            .collect();
        let mut per_line = FxHashMap::<Line, usize>::default();
        let mut split = FxHashSet::<Line>::default();
        for entry in replayed.iter().flatten() {
            let line = Line::of_optional(locked[*entry].version.as_ref());
            if *per_line.entry(line).or_insert(*entry) != *entry {
                split.insert(line);
            }
        }
        for entry in &mut replayed {
            if entry.is_some_and(|e| split.contains(&Line::of_optional(locked[e].version.as_ref())))
            {
                *entry = None;
            }
        }

        let refspec = |request: &PendingRequest<'a>| match &request.udep.source {
            SourceSpec::Git { refspec, .. } => refspec.clone(),
            SourceSpec::Path { .. } => unreachable!("path requests are not placed"),
        };
        // Requests whose edge selects the root's path override replay too.
        let held_by_path: Vec<bool> = pending
            .iter()
            .map(|request| path.is_some_and(|path| self.replays_to_path(request, path)))
            .collect();
        let missed = |index: usize| replayed[index].is_none() && !held_by_path[index];
        let fresh = (0..pending.len()).any(missed);
        // Under --locked (or CI) a lock miss fails before anything is
        // fetched; the drift check would reject the result anyway.
        if fresh && self.options.strict_mode() {
            let missed: Vec<String> = (0..pending.len())
                .filter(|&index| missed(index))
                .map(|index| format!("'{}'", refspec(&pending[index]).request_string()))
                .collect();
            return Err(format!(
                "the lockfile has no entry for '{}' that matches {}; {}",
                package,
                missed.join(", "),
                self.options.refresh_remedy()
            ));
        }

        // Fixed selections first: their lines decide whether the releases
        // are needed at all.
        let mut fixed_info = FxHashMap::<git2::Oid, FixedInfo>::default();
        let mut missing_refs = Vec::new();
        let mut fixed_at: Vec<Option<(git2::Oid, Option<semver::Version>)>> =
            vec![None; pending.len()];
        for (index, request) in pending.iter().enumerate() {
            match (refspec(request), replayed[index]) {
                (RefSpec::Version(_), _) => {}
                (fixed, Some(entry)) => {
                    let lines::Locked { revision, version } = locked[entry].clone();
                    let selector_tag = match &fixed {
                        RefSpec::Tag(tag) => Some(tag.to_string()),
                        _ => None,
                    };
                    // The lock's tag only helps fetch the commit; it is
                    // recorded again only if the commit is still a release.
                    let routes = selector_tag
                        .iter()
                        .chain(locked_entries[entry].tag.iter())
                        .map(|tag| Route::Ref(format!("refs/tags/{tag}")))
                        .collect();
                    merge_fixed(
                        &mut fixed_info,
                        revision,
                        FixedInfo {
                            tag: selector_tag,
                            routes,
                            release: None,
                        },
                    );
                    fixed_at[index] = Some((revision, version));
                }
                (fixed, None) => match self.fixed_want(name, &url, &fixed)? {
                    Ok((revision, version, info)) => {
                        merge_fixed(&mut fixed_info, revision, info);
                        fixed_at[index] = Some((revision, version));
                    }
                    // A ref the remote does not have is a provisional
                    // conflict: its parent may yet be displaced.
                    Err(message) => {
                        missing_refs.push(format!("cannot resolve '{package}': {message}"))
                    }
                },
            }
        }

        // The releases are needed for a fresh SemVer request, or for a fresh
        // fixed selection on a line a SemVer request replays to, which then
        // needs a release.
        let is_version = |index: usize| matches!(refspec(&pending[index]), RefSpec::Version(_));
        let semver_lines: FxHashSet<Line> = (0..pending.len())
            .filter(|&index| is_version(index))
            .filter_map(|index| replayed[index])
            .map(|entry| Line::of_optional(locked[entry].version.as_ref()))
            .collect();
        let fresh_fixed =
            (0..pending.len()).any(|index| !is_version(index) && replayed[index].is_none());
        let needs_releases = (0..pending.len()).any(|index| missed(index) && is_version(index))
            || (0..pending.len()).any(|index| {
                replayed[index].is_none()
                    && fixed_at[index].as_ref().is_some_and(|(_, version)| {
                        semver_lines.contains(&Line::of_optional(version.as_ref()))
                    })
            });
        // With a root path dependency, placement is first tried with only
        // its version: when every request fits its line, the releases would
        // not change the result, and the package needs no network. That
        // holds only while no other line can be occupied without a fresh
        // request, so the lock must hold no other line of the package.
        let path_first = path_version.is_some()
            && !fresh_fixed
            && locked
                .iter()
                .all(|entry| covered(Line::of_optional(entry.version.as_ref())));
        let mut releases = Releases::default();
        if needs_releases && !path_first {
            self.lock_cache()?;
            releases = self.releases(name, &url)?;
        }

        // Whether a fixed selection is a release is decided by the current
        // releases, never by the lock. (Path-first placement has no fixed
        // selections, so its later listing changes no flag here.)
        let mut requests = Vec::with_capacity(pending.len());
        for (index, request) in pending.iter().enumerate() {
            let refspec = refspec(request);
            let text = format!(
                "'{}' requires '{}' {}",
                request.parent.package.0,
                package,
                refspec.request_string()
            );
            let want = match (&refspec, fixed_at[index].clone()) {
                (RefSpec::Version(req), _) => lines::Want::Release(req.clone()),
                (_, Some((revision, version))) => {
                    let release = releases.release_of(revision, version.as_ref());
                    if let (Some(release), Some(info)) = (release, fixed_info.get_mut(&revision)) {
                        info.release = Some(release.into());
                    }
                    lines::Want::Fixed {
                        revision,
                        version,
                        release: release.is_some(),
                    }
                }
                // Its ref is missing; it is not placed.
                (_, None) => continue,
            };
            requests.push(lines::Request {
                key: index,
                text,
                want,
                replayed: replayed[index],
                held_by_path: held_by_path[index],
            });
        }

        let mut input = lines::Input {
            requests,
            candidates: releases
                .candidates
                .iter()
                .map(|release| release.candidate.clone())
                .collect(),
            locked: locked.clone(),
            path: path_version
                .clone()
                .map(|version| lines::Override { version }),
        };
        let mut placement = lines::place(&input);
        let placed_all = placement.requests.iter().all(|(_, placed)| placed.is_ok())
            && !placement
                .lines
                .values()
                .any(|outcome| matches!(outcome, lines::Outcome::Conflict(_)));
        if path_first && needs_releases && !placed_all {
            self.lock_cache()?;
            releases = self.releases(name, &url)?;
            input.candidates = releases
                .candidates
                .iter()
                .map(|release| release.candidate.clone())
                .collect();
            placement = lines::place(&input);
        }

        // A line that conflicts while holding a replayed lock entry whose
        // recorded version its manifest contradicts is a lock miss for that
        // entry: it sat on the wrong line, so the package resolves again
        // without it. A correct entry stays locked; the conflict is then
        // provisional, like any other.
        if !self.options.strict_mode() {
            let mut unlocked_any = false;
            for (line, outcome) in &placement.lines {
                if !matches!(outcome, lines::Outcome::Conflict(_)) {
                    continue;
                }
                for (index, placed) in &placement.requests {
                    if placed.as_ref().ok() == Some(line)
                        && let Some(entry) = replayed[*index]
                        && self.locked_version_is_stale(
                            &package,
                            &url,
                            &locked_entries[entry],
                            &locked[entry],
                        )
                    {
                        unlocked_any |= self.unlocked.insert(locked_entries[entry].node.clone());
                    }
                }
            }
            if unlocked_any {
                return self.place_package(name, pending, path, pass);
            }
        }
        pass.conflicts.extend(missing_refs);

        let mut selected = BTreeMap::<Line, RPkg<'a>>::new();
        for (line, outcome) in &placement.lines {
            let on_line: Vec<String> = placement
                .requests
                .iter()
                .filter(|(_, placed)| placed.as_ref().ok() == Some(line))
                .map(|(index, _)| refspec(&pending[*index]).request_string().to_string())
                .collect();
            let chosen = match outcome {
                lines::Outcome::Conflict(message) => {
                    pass.conflicts
                        .push(format!("cannot resolve '{package}': {message}"));
                    continue;
                }
                lines::Outcome::Path => {
                    selected.insert(*line, path.expect("a path outcome has a path"));
                    continue;
                }
                lines::Outcome::Locked(index) => {
                    let revision = locked[*index].revision;
                    let entry = &locked_entries[*index];
                    Chosen {
                        revision,
                        tag: entry.tag.clone(),
                        index_entry: None,
                        locked_hash: entry.tree_hash.clone(),
                        indexed: entry.source_type == LockSourceType::Index,
                        routes: Vec::new(),
                        release_version: None,
                        locked: Some((entry.node.clone(), locked[*index].version.clone())),
                    }
                }
                lines::Outcome::Fixed { revision, release } => {
                    let info = fixed_info.get(revision).cloned().unwrap_or_default();
                    // Only a selection placed as a release is recorded as
                    // one, and its release tag is then checked like any
                    // release's; otherwise only the selector's own tag is.
                    match info.release.filter(|_| *release) {
                        Some(release) => {
                            let mut routes = info.routes;
                            routes.insert(0, Route::Ref(format!("refs/tags/{}", release.tag)));
                            Chosen {
                                revision: *revision,
                                tag: Some(release.tag),
                                indexed: release.entry.is_some(),
                                index_entry: release.entry,
                                locked_hash: None,
                                routes,
                                release_version: Some(release.version),
                                locked: None,
                            }
                        }
                        None => Chosen {
                            revision: *revision,
                            tag: info.tag,
                            indexed: false,
                            index_entry: None,
                            locked_hash: None,
                            routes: info.routes,
                            release_version: None,
                            locked: None,
                        },
                    }
                }
                lines::Outcome::Candidate(index) => {
                    let release = &releases.candidates[*index];
                    if let Some(note) = &release.ambiguous {
                        pass.conflicts
                            .push(format!("cannot resolve '{package}': {note}"));
                        continue;
                    }
                    if let Some(listing) = &releases.listing {
                        let reqs = release_reqs(&placement, pending, *line);
                        if let Some(note) = newer_unbuildable(
                            listing,
                            &reqs,
                            *line,
                            &release.candidate.version,
                            &package,
                        ) {
                            self.taro_notes
                                .insert((package.clone(), release.candidate.revision), note);
                        }
                    }
                    Chosen {
                        revision: release.candidate.revision,
                        tag: Some(release.tag.clone()),
                        indexed: release.entry.is_some(),
                        index_entry: release.entry.clone(),
                        locked_hash: None,
                        routes: vec![Route::Ref(format!("refs/tags/{}", release.tag))],
                        release_version: Some(release.candidate.version.clone()),
                        locked: None,
                    }
                }
            };
            let locked_node = chosen.locked.as_ref().map(|(node, _)| node.clone());
            match self.materialize(name, &url, chosen)? {
                Some(selection) => {
                    selected.insert(*line, selection);
                    pass.group_requests
                        .entry(selection)
                        .or_default()
                        .extend(on_line);
                }
                None => {
                    // A locked selection that can no longer be used is a lock
                    // miss for that entry alone: the package resolves again
                    // without it, unless the lock may not change.
                    let node = locked_node.expect("only locked selections are refused");
                    if self.options.strict_mode() || !self.unlocked.insert(node) {
                        return Err(format!(
                            "the locked selection of '{package}' cannot be used"
                        ));
                    }
                    return self.place_package(name, pending, path, pass);
                }
            }
        }

        for (index, placed) in &placement.requests {
            let request = &pending[*index];
            match placed {
                Ok(line) => {
                    if let Some(selection) = selected.get(line) {
                        pass.edges
                            .insert((request.parent, request.alias.clone()), *selection);
                        let refspec = refspec(request);
                        let published = matches!(
                            (&refspec, &selection.source),
                            (
                                RefSpec::Version(_),
                                ResolvedSource::Git { indexed: true, .. }
                            )
                        );
                        let local = matches!(selection.source, ResolvedSource::Path { .. });
                        if refspec.is_mutable() && !published && !local {
                            self.warn_once(format!(
                                "dependency '{}' uses mutable selector '{}'",
                                package,
                                refspec.request_string()
                            ));
                        }
                    }
                }
                Err(message) => {
                    // Name the Taro version when only releases this Taro
                    // cannot build would satisfy the request.
                    let message = match (&releases.listing, refspec(request)) {
                        (Some(listing), RefSpec::Version(req)) => {
                            index::select(listing, &[req], None)
                                .err()
                                .unwrap_or_else(|| message.clone())
                        }
                        _ => message.clone(),
                    };
                    pass.conflicts
                        .push(format!("cannot resolve '{package}': {message}"))
                }
            }
        }
        Ok(())
    }

    /// The releases `name` may be selected from: buildable, non-yanked index
    /// versions for an indexed package, SemVer tags otherwise.
    fn releases(&mut self, name: &PackageIdentifier, url: &str) -> Result<Releases, String> {
        let package = name.0.clone();
        if let Some(listing) = self.index_versions(name)? {
            let mut candidates = Vec::new();
            for entry in listing
                .entries
                .iter()
                .filter(|entry| !entry.yanked && entry.buildable())
            {
                candidates.push(Release {
                    candidate: lines::Candidate {
                        version: entry.version()?,
                        revision: entry.revision()?,
                    },
                    tag: entry.tag.clone(),
                    entry: Some(entry.clone()),
                    ambiguous: None,
                });
            }
            return Ok(Releases {
                candidates,
                listing: Some(listing),
            });
        }
        let left_index = index::indexable(&package)
            && self.lockfile.as_ref().is_some_and(|lock| {
                lock.package.iter().any(|entry| {
                    entry.source_type == LockSourceType::Index && entry.name == package.as_str()
                })
            });
        if left_index {
            self.warn_once(format!(
                "'{}' is no longer in the package index; it now resolves through Git",
                package
            ));
        }
        let store = git::open_store(&package)?;
        let refs = self.remote_refs(name, &store, url)?;
        // `1.2.0` and `v1.2.0` name the same version, so they must point at
        // the same commit.
        let mut by_version = BTreeMap::<semver::Version, Vec<(String, git2::Oid)>>::new();
        for (tag, &commit) in &refs.tags {
            if let Some(version) = git::parse_tag_version(tag) {
                by_version
                    .entry(version)
                    .or_default()
                    .push((tag.clone(), commit));
            }
        }
        let candidates = by_version
            .into_iter()
            .map(|(version, mut tags)| {
                tags.sort();
                let (tag, revision) = tags.last().cloned().expect("at least one tag");
                let ambiguous = tags.iter().find(|(_, commit)| *commit != revision).map(|(other, _)| {
                    format!("tags `{other}` and `{tag}` name the same version but point at different commits")
                });
                Release {
                    candidate: lines::Candidate { version, revision },
                    tag,
                    entry: None,
                    ambiguous,
                }
            })
            .collect();
        Ok(Releases {
            candidates,
            listing: None,
        })
    }

    /// Resolves a tag, branch, commit or default branch request through Git,
    /// to its commit and the version its manifest declares.
    fn fixed_want(
        &mut self,
        name: &PackageIdentifier,
        url: &str,
        refspec: &RefSpec,
    ) -> Result<Result<(git2::Oid, Option<semver::Version>, FixedInfo), String>, String> {
        let package = name.0.clone();
        self.lock_cache()?;
        let store = git::open_store(&package)?;
        let refs = self.remote_refs(name, &store, url)?;
        let selection = match select_fixed(refs, refspec) {
            Ok(selection) => selection,
            Err(err) => {
                return Ok(Err(format!(
                    "failed to resolve selector '{}' for '{}' from '{}': {}",
                    refspec.request_string(),
                    package,
                    git::redact(url),
                    err
                )));
            }
        };
        let mut routes = selection.routes.clone();
        if !routes.iter().any(|route| matches!(route, Route::Commit)) {
            routes.push(Route::Commit);
        }
        git::fetch_commit(&store, url, selection.revision, &routes)?;
        let text =
            tree::read_text(&store, selection.revision, MANIFEST_FILE)?.ok_or_else(|| {
                format!(
                    "'{}' at {} has no {}",
                    git::redact(url),
                    selection.revision,
                    MANIFEST_FILE
                )
            })?;
        let version = manifest_version(&text).map_err(|e| {
            format!(
                "the manifest of '{}' at {} is invalid: {}",
                package, selection.revision, e
            )
        })?;
        let info = FixedInfo {
            tag: selection.tag.clone(),
            routes,
            release: None,
        };
        Ok(Ok((selection.revision, version, info)))
    }

    /// Fetches and checks the chosen revision, returning its selection, or
    /// `None` for a locked revision that can no longer be used: this Taro
    /// cannot build it, or its manifest is not the version the lock says.
    fn materialize(
        &mut self,
        name: &PackageIdentifier,
        url: &str,
        chosen: Chosen,
    ) -> Result<Option<RPkg<'a>>, String> {
        let package = name.0.clone();
        let key = (
            package.clone(),
            chosen.revision,
            chosen.tag.clone(),
            chosen.indexed,
            chosen.locked_hash.clone(),
            chosen.release_version.clone(),
            chosen.locked.as_ref().map(|(_, version)| version.clone()),
        );
        if let Some(selection) = self.materialized.get(&key) {
            return Ok(Some(*selection));
        }
        let revision = chosen.revision;
        if let Some(tree_hash) = &chosen.locked_hash {
            self.ensure_locked_install(&package, url, revision, chosen.tag.as_deref(), tree_hash)?;
        } else {
            self.lock_cache()?;
            let store = git::open_store(&package)?;
            if let Some(entry) = &chosen.index_entry {
                // The release tag must still point at the indexed commit, even
                // when the store already has it: this rejects a moved tag, and
                // a commit served from another repository in the same fork
                // network. The fetch checks the tag again.
                match self.remote_refs(name, &store, url)?.tags.get(&entry.tag) {
                    Some(tagged) if *tagged == revision => {}
                    Some(tagged) => {
                        return Err(format!(
                            "the tag `{}` of '{}' now points at {}, not {} as published in the package index",
                            entry.tag, package, tagged, revision
                        ));
                    }
                    None => {
                        return Err(format!(
                            "'{}' no longer has the tag `{}` that version {} was published from",
                            package, entry.tag, entry.version
                        ));
                    }
                }
                let release_tag = Route::Ref(format!("refs/tags/{}", entry.tag));
                git::fetch_commit(&store, url, revision, &[release_tag])?;
                let tree_hash = tree::hash_commit(&store, revision)?;
                if tree_hash != entry.tree_hash {
                    return Err(format!(
                        "'{}' {} does not match the package index (its tree hash is '{}', the index says '{}')",
                        package, entry.version, tree_hash, entry.tree_hash
                    ));
                }
            } else {
                let mut routes = chosen.routes.clone();
                if !routes.iter().any(|route| matches!(route, Route::Commit)) {
                    routes.push(Route::Commit);
                }
                git::fetch_commit(&store, url, revision, &routes)?;
            }
        }

        // A fresh selection is read from Git objects; a locked one from its
        // verified install.
        let destination = installed_path(&package, revision)?;
        let manifest_text = if chosen.locked_hash.is_some() {
            let path = destination.join(MANIFEST_FILE);
            std::fs::read_to_string(&path)
                .map_err(|e| format!("failed to read '{}': {}", path.display(), e))?
        } else {
            let store = git::open_store(&package)?;
            tree::read_text(&store, revision, MANIFEST_FILE)?.ok_or_else(|| {
                format!(
                    "'{}' at {} has no {}",
                    git::redact(url),
                    revision,
                    MANIFEST_FILE
                )
            })?
        };
        // The Taro version is read before the rest of the manifest, so a
        // manifest written for a newer Taro reports that rather than what this
        // Taro cannot read, and a locked one can still be replaced. An invalid
        // one is an error, never a reason to resolve again.
        let declared = read_declared(&manifest_text)
            .map_err(|e| {
                let mut message = format!(
                    "the manifest of '{}' at {} is invalid: {}",
                    package, revision, e
                );
                if chosen.locked_hash.is_some() {
                    message.push_str(if self.options.offline {
                        "; `taro update` resolves it again"
                    } else {
                        "; `--update-lock` resolves it again"
                    });
                }
                message
            })?
            .taro;
        if let Some(entry) = &chosen.index_entry {
            // Compared by meaning: a missing `taro` is 0.1.0 on either side,
            // so lines written before the field existed still match.
            if toolchain::declared(declared.as_ref()) != toolchain::declared(entry.taro()?.as_ref())
            {
                return Err(format!(
                    "the Taro version in the manifest of '{}' {} differs from its package index entry",
                    package, entry.version
                ));
            }
        }
        if !toolchain::buildable(declared.as_ref()) {
            if chosen.locked_hash.is_some() && !self.options.strict_mode() {
                return Ok(None);
            }
            toolchain::check(&package, declared.as_ref())?;
        }
        let manifest = toml::from_str::<Manifest>(&manifest_text).map_err(|e| {
            format!(
                "failed to parse the manifest of '{}' at {}: {}",
                package, revision, e
            )
        })?;
        if let Some(entry) = &chosen.index_entry {
            if manifest.package.version.as_ref() != Some(&entry.version()?) {
                return Err(format!(
                    "the manifest of '{}' at {} is not version {}, as the package index says",
                    package, revision, entry.version
                ));
            }
            let published = index::manifest_dependencies(&manifest).map_err(|e| {
                format!(
                    "'{}' {} is not a valid indexed release: {}",
                    package, entry.version, e
                )
            })?;
            if !index::same_dependencies(&published, &entry.deps) {
                return Err(format!(
                    "the dependencies in the manifest of '{}' {} differ from its package index entry",
                    package, entry.version
                ));
            }
        } else if let Some(version) = &chosen.release_version
            && manifest.package.version.as_ref() != Some(version)
        {
            // A release is the commit its tag names, and that commit's
            // manifest says which version it is.
            let found = manifest
                .package
                .version
                .as_ref()
                .map_or_else(|| "no version".to_string(), |v| format!("version {v}"));
            return Err(format!(
                "'{}' tags {} as `{}`, but its manifest declares {}",
                package,
                revision,
                chosen.tag.as_deref().unwrap_or_default(),
                found
            ));
        }
        if let Some((_, locked_version)) = &chosen.locked
            && manifest.package.version != *locked_version
        {
            // A stale or edited lock entry is a lock miss.
            if !self.options.strict_mode() {
                return Ok(None);
            }
            return Err(format!(
                "the lockfile says '{}' at {} is version {}, but its manifest declares {}; {}",
                package,
                revision,
                locked_version
                    .as_ref()
                    .map_or_else(|| "none".to_string(), ToString::to_string),
                manifest
                    .package
                    .version
                    .as_ref()
                    .map_or_else(|| "none".to_string(), ToString::to_string),
                self.options.refresh_remedy(),
            ));
        }
        let manifest = manifest.normalize(&destination, &DiskSources)?;
        if manifest.path != *name {
            return Err(format!(
                "'{}' at {} is the package '{}', not '{}'",
                git::redact(url),
                revision,
                manifest.path.0,
                package
            ));
        }

        let selection = self.intern_rdep(ResolvedPackage {
            package: name.clone(),
            version: manifest.version.clone(),
            source: ResolvedSource::Git {
                url: url.into(),
                revision,
                tag: chosen.tag.map(EcoString::from),
                indexed: chosen.indexed,
            },
            kind: manifest.kind,
            no_std_prelude: manifest.no_std_prelude,
        });
        if let Some(hash) = chosen.locked_hash {
            self.installed_tree_hashes.insert(selection, hash);
        }
        self.package_manifests.entry(selection).or_insert(manifest);
        self.materialized.insert(key, selection);
        Ok(Some(selection))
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
    /// Every fetch and install takes the package cache lock first, so an
    /// offline sync stops here, without waiting for a build that holds it.
    fn lock_cache(&mut self) -> Result<(), String> {
        if self.options.offline {
            return Err(
                "some dependencies are not downloaded yet; run `taro build` to fetch them".into(),
            );
        }
        if self.cache_lock.is_none() {
            self.cache_lock = Some(lock_package_cache()?);
        }
        Ok(())
    }

    fn cache_package_resolution_map(&mut self) {
        for (&package, unresolved) in &self.package_dependencies {
            let mut resolved = FxHashMap::default();
            for (alias, _) in unresolved {
                let Some(&selection) = self.edges.get(&(package, alias.clone())) else {
                    unreachable!("expected dependency resolution")
                };
                resolved.insert(alias.clone(), selection);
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
        // The compiler tells packages apart by identifier alone.
        let mut identifiers = FxHashMap::default();
        for ((_, identifier), package) in &packages {
            if let Some(other) = identifiers.insert(identifier.clone(), *package)
                && other != *package
            {
                eprintln!(
                    "error: '{}' and '{}' would share the identifier '{}'",
                    other.package.0, package.package.0, identifier
                );
                return Err(ReportedError);
            }
        }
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
        let mut owners = FxHashMap::<String, RPkg<'a>>::default();
        for selection in &selections {
            let node = lockfile::node_from_resolved(selection.as_ref(), &lock_dir)?;
            if let Some(other) = owners.insert(node.clone(), *selection)
                && other.source != selection.source
            {
                return Err(format!(
                    "'{}' and '{}' would share the lock node '{node}'",
                    other.package.0, selection.package.0
                ));
            }
            node_map.insert(*selection, node);
        }

        // The edges of `package`, with the request each alias makes.
        let edges_of = |package: RPkg<'a>| -> Result<BTreeMap<String, LockEdge>, String> {
            let mut deps = BTreeMap::new();
            for (alias, udep) in self
                .package_dependencies
                .get(&package)
                .into_iter()
                .flatten()
            {
                let Some(dependency) = self.edges.get(&(package, alias.clone())) else {
                    continue;
                };
                if *dependency == root {
                    continue;
                }
                let node = node_map.get(dependency).ok_or_else(|| {
                    format!("missing node id for dependency '{}'", dependency.package.0)
                })?;
                let request = match &udep.source {
                    SourceSpec::Path { .. } => "path".to_string(),
                    SourceSpec::Git { refspec, .. } => refspec.request_string().to_string(),
                };
                deps.insert(
                    alias.to_string(),
                    LockEdge {
                        node: node.clone(),
                        request,
                    },
                );
            }
            Ok(deps)
        };

        let mut output = LockFile::new();
        output.root.deps = edges_of(root)?;
        for selection in selections {
            let node = node_map
                .get(&selection)
                .cloned()
                .ok_or_else(|| format!("missing node id for '{}'", selection.package.0))?;
            let deps = edges_of(selection)?;
            let version = selection.version.as_ref().map(ToString::to_string);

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
                    version,
                    tree_hash: None,
                    deps,
                },
                ResolvedSource::Git {
                    url,
                    revision,
                    tag,
                    indexed,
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
                        requests: self
                            .group_requests
                            .get(&selection)
                            .cloned()
                            .unwrap_or_default(),
                        revision: Some(revision.to_string()),
                        tag: tag.as_ref().map(ToString::to_string),
                        version,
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

/// A commit a fixed selector names.
#[derive(Debug)]
struct Selection {
    revision: git2::Oid,
    /// The tag it was selected through, recorded in the lockfile.
    tag: Option<String>,
    /// How to fetch it, preferring advertised refs.
    routes: Vec<Route>,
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
    use super::SyncOptions;
    use crate::package::git::RemoteRefs;
    use crate::package::lockfile;
    use crate::package::manifest::RefSpec;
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
    fn default_branch_follows_the_remote_head() {
        let mut refs = refs(&[]);
        refs.branches.insert("trunk".into(), oid(7));
        refs.branches.insert("main".into(), oid(8));
        refs.default_branch = Some("trunk".into());
        let selection =
            super::select_fixed(&refs, &RefSpec::DefaultBranch).expect("default branch");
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
        offline: false,
    };

    #[test]
    fn fresh_syncs_lock_the_selected_tag() {
        let fixture = git_fixture("fresh-sync", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        assert_eq!(lock.version, 4);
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
        // Version 3 locks have no request edges, so they are regenerated.
        let v3 = "version = 3\ngenerated_by = \"taro 0.1.0\"\npackage = []\n";
        std::fs::write(&lock_path, v3).expect("v3 lock");
        assert!(!fixture.sync(LOCKED), "--locked cannot rewrite the lock");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().version, 4);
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
            offline: false,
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
        fixture.sync_fails_with(SyncOptions::default(), "needs a release, but");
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
        let _missing = fixture.unreachable_index();
        // The locked 1.2.0 does not satisfy ^1.3: a lock miss.
        fixture.require("version = \"^1.3\"", "");
        let (ok, reported) = fixture.sync_reporting(LOCKED);
        assert!(!ok);
        assert!(reported.contains("has no entry for"), "{reported}");
        assert!(reported.contains("'version:^1.3'"), "{reported}");
        assert!(!reported.contains("package index"), "{reported}");
        // It satisfies ^1.1, so the edge replays, but the edited request is
        // drift.
        fixture.require("version = \"^1.1\"", "");
        let (ok, reported) = fixture.sync_reporting(LOCKED);
        assert!(!ok, "the edited request is drift");
        assert!(!reported.contains("has no entry for"), "{reported}");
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

    const A: &str = "github.com/example/a";

    /// Root requires DEP `root_req` (through the fixture's upstream) and the
    /// path package `a`, which requires DEP `a_req`. Upstream has releases
    /// 1.0.0, 1.4.0 and 2.1.0.
    fn two_lines(label: &str, root_req: &str, a_req: &str) -> GitFixture {
        let fixture = git_fixture(label, &dep_manifest(DEP, "1.0.0"));
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        repo.tag_delete("v1.2.0").expect("drop the fixture's tag");
        tag(&repo, "v1.0.0", fixture.revision);
        fixture.release("v1.4.0", &dep_manifest(DEP, "1.4.0"));
        fixture.release("v2.1.0", &dep_manifest(DEP, "2.1.0"));
        let a = fixture.root.parent().unwrap().join("a");
        write_manifest(
            &a,
            &format!(
                "[package]\nname = \"{A}\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = \"{a_req}\"\n"
            ),
        );
        fixture.require(
            &format!("version = \"{root_req}\""),
            &format!("\"{A}\" = {{ path = \"../a\" }}\n"),
        );
        fixture
    }

    /// The locked version each edge into DEP selects, by parent name.
    fn dep_versions(lock: &lockfile::LockFile) -> Vec<(String, String)> {
        let version_of = |node: &str| {
            let entry = lock
                .package
                .iter()
                .find(|entry| entry.node == node)
                .expect("node");
            entry.version.clone().unwrap_or_default()
        };
        let mut out = Vec::new();
        if let Some(edge) = lock.root.deps.get("dep") {
            out.push(("root".to_string(), version_of(&edge.node)));
        }
        for entry in &lock.package {
            if let Some(edge) = entry.deps.get("dep") {
                out.push((entry.name.clone(), version_of(&edge.node)));
            }
        }
        out.sort();
        out
    }

    #[test]
    fn major_versions_get_one_copy_each() {
        let fixture = two_lines("two-majors", "^2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        assert_eq!(
            dep_versions(&lock),
            vec![
                (A.to_string(), "1.4.0".to_string()),
                ("root".to_string(), "2.1.0".to_string())
            ]
        );
        let copies: Vec<_> = lock
            .package
            .iter()
            .filter(|entry| entry.name == DEP)
            .collect();
        assert_eq!(copies.len(), 2);
        assert_eq!(lock.root.deps["dep"].request, "version:^2");

        // The compiler sees two packages with different identifiers.
        let graph = match super::sync_dependencies(fixture.root.clone(), LOCKED) {
            Ok(graph) => graph,
            Err(_) => panic!("the written lock is current"),
        };
        let mut identifiers: Vec<_> = graph
            .ordered_packages()
            .filter(|(_, package)| package.package.0 == DEP)
            .map(|(_, package)| package.unique_identifier().expect("identifier").to_string())
            .collect();
        identifiers.dedup();
        assert_eq!(identifiers.len(), 2, "{identifiers:?}");
        assert!(
            identifiers.iter().all(|id| id.len() == "dep-".len() + 16),
            "{identifiers:?}"
        );
    }

    #[test]
    fn requests_on_one_line_share_a_copy() {
        let fixture = two_lines("one-line", "^1.2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        assert_eq!(
            dep_versions(&lock),
            vec![
                (A.to_string(), "1.4.0".to_string()),
                ("root".to_string(), "1.4.0".to_string())
            ]
        );
        assert_eq!(
            lock.package
                .iter()
                .filter(|entry| entry.name == DEP)
                .count(),
            1
        );
    }

    #[test]
    fn locked_builds_replay_every_copy_offline() {
        let fixture = two_lines("two-majors-offline", "^2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        let before = fixture.lock();
        std::fs::remove_dir_all(&fixture.upstream).expect("remove upstream");
        assert!(fixture.sync(LOCKED), "both copies replay from the lock");
        assert!(lockfile::equivalent(&before, &fixture.lock()));
        assert!(
            fixture.sync(SyncOptions::default()),
            "replays without the remote"
        );
    }

    #[test]
    fn newer_releases_do_not_move_locked_copies() {
        let fixture = two_lines("two-majors-locked", "^2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        fixture.release("v1.5.0", &dep_manifest(DEP, "1.5.0"));
        fixture.release("v2.2.0", &dep_manifest(DEP, "2.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(
            dep_versions(&fixture.lock()),
            vec![
                (A.to_string(), "1.4.0".to_string()),
                ("root".to_string(), "2.1.0".to_string())
            ]
        );
        assert!(fixture.sync(SyncOptions {
            update_lock: true,
            ..SyncOptions::default()
        }));
        assert_eq!(
            dep_versions(&fixture.lock()),
            vec![
                (A.to_string(), "1.5.0".to_string()),
                ("root".to_string(), "2.2.0".to_string())
            ]
        );
    }

    #[test]
    fn path_dependencies_replace_only_their_line() {
        let fixture = two_lines("path-line", "^2", "^1");
        let local = fixture.root.parent().unwrap().join("local-dep");
        write_manifest(&local, &dep_manifest(DEP, "1.9.0"));
        // The root uses its local copy of line 1, which `a` then gets, and
        // nothing requests line 2.
        let a = fixture.root.parent().unwrap().join("a");
        write_manifest(
            &a,
            &format!(
                "[package]\nname = \"{A}\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = \"^1\"\n"
            ),
        );
        write_manifest(
            &fixture.root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"{DEP}\" = {{ path = \"../local-dep\" }}\n\"{A}\" = {{ path = \"../a\" }}\n"
            ),
        );
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        let entry = |node: &str| {
            lock.package
                .iter()
                .find(|entry| entry.node == node)
                .unwrap()
        };
        let a_entry = lock.package.iter().find(|entry| entry.name == A).unwrap();
        assert_eq!(
            entry(&a_entry.deps["dep"].node).source_type,
            lockfile::LockSourceType::Path
        );
        assert_eq!(a_entry.deps["dep"].node, lock.root.deps["dep"].node);
        // `a`'s edge replays to the override, so a locked build needs no
        // network (the package's URL is unreachable here).
        assert!(fixture.sync(LOCKED), "the path edge replays");

        let (_, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(!reported.contains("mutable selector"), "{reported}");

        // A request its version does not satisfy needs the other releases:
        // here, unreachable.
        write_manifest(
            &a,
            &format!(
                "[package]\nname = \"{A}\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = \"^1.10\"\n"
            ),
        );
        assert!(!fixture.sync(SyncOptions::default()));
    }

    #[test]
    fn unindexed_releases_must_be_the_version_their_tag_names() {
        let fixture = git_fixture("tag-version", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.2.5"));
        fixture.sync_fails_with(
            SyncOptions::default(),
            "but its manifest declares version 1.2.5",
        );
        // Before, a mismatched tag was skipped for an older one; now it is an
        // error, so one commit is one version on one line.
        fixture.release(
            "v1.4.0",
            &format!("[package]\nname = \"{DEP}\"\nkind = \"library\"\n"),
        );
        fixture.sync_fails_with(
            SyncOptions::default(),
            "but its manifest declares no version",
        );
    }

    #[test]
    fn packages_cannot_require_themselves() {
        let fixture = git_fixture("self-require", &dep_manifest(DEP, "1.2.0"));
        write_manifest(
            &fixture.root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/root\" = { version = \"^1\", alias = \"me\" }\n",
        );
        fixture.sync_fails_with(
            SyncOptions::default(),
            "requires its own package name as 'me'",
        );
    }

    #[test]
    fn alternating_selections_are_an_error() {
        // The design's example: with A 1.1 requiring B =1.0.0 and B 1.1
        // requiring A =1.0.0, the passes alternate between the two pairs.
        const B: &str = "github.com/example/b";
        let fixture = git_fixture("alternating", &dep_manifest(DEP, "1.0.0"));
        let a = Repository::open(&fixture.upstream).expect("upstream");
        a.tag_delete("v1.2.0").expect("drop the fixture's tag");
        tag(&a, "v1.0.0", fixture.revision);
        fixture.release(
            "v1.1.0",
            &format!(
                "{}\n[require]\n\"{B}\" = \"=1.0.0\"\n",
                dep_manifest(DEP, "1.1.0")
            ),
        );
        let b_upstream = fixture.root.parent().unwrap().join("b-upstream");
        std::fs::create_dir_all(&b_upstream).expect("b upstream");
        let b = Repository::init(&b_upstream).expect("b repo");
        let first = commit_file(&b, &b_upstream, &dep_manifest(B, "1.0.0"));
        tag(&b, "v1.0.0", first);
        let second = commit_file(
            &b,
            &b_upstream,
            &format!(
                "{}\n[require]\n\"{DEP}\" = \"=1.0.0\"\n",
                dep_manifest(B, "1.1.0")
            ),
        );
        tag(&b, "v1.1.0", second);
        fixture.require(
            "version = \"^1\"",
            &format!(
                "\"{B}\" = {{ version = \"^1\", git = \"{}\" }}\n",
                b_upstream.display()
            ),
        );
        fixture.sync_fails_with(SyncOptions::default(), "keeps changing its selections");
    }

    /// Writes a library at `../{dir}` requiring DEP as `requirement` (a TOML
    /// value), and returns the root's line requiring it by path.
    fn path_library(fixture: &GitFixture, dir: &str, requirement: &str) -> String {
        let name = format!("github.com/example/{dir}");
        write_manifest(
            &fixture.root.parent().unwrap().join(dir),
            &format!(
                "[package]\nname = \"{name}\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = {requirement}\n"
            ),
        );
        format!("\"{name}\" = {{ path = \"../{dir}\" }}\n")
    }

    /// Writes a root that requires DEP through `dep` (a TOML value) and
    /// `extra` lines.
    fn root_requiring(fixture: &GitFixture, dep: &str, extra: &str) {
        write_manifest(
            &fixture.root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n\"{DEP}\" = {dep}\n{extra}"
            ),
        );
    }

    impl GitFixture {
        fn edit_lock(&self, edit: impl FnOnce(&mut lockfile::LockFile)) {
            let mut lock = self.lock();
            edit(&mut lock);
            lockfile::write(&self.root.join("package.lock"), &lock).expect("write lock");
        }
    }

    #[test]
    fn a_tag_naming_another_version_is_checked_on_every_line() {
        // `v2.0.0` tags a commit whose manifest declares 1.0.0. Pinned by
        // tag, it sits on line 1; as the release `^2` selects, it must fail
        // the version check even though line 1 already fetched it.
        let fixture = git_fixture("fixed-then-release", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v2.0.0", &dep_manifest(DEP, "1.0.0"));
        let a = path_library(&fixture, "a", "\"^2\"");
        fixture.require("tag = \"v2.0.0\"", &a);
        fixture.sync_fails_with(
            SyncOptions::default(),
            "but its manifest declares version 1.0.0",
        );
    }

    #[test]
    fn locked_branch_pins_at_a_release_serve_new_semver_requests() {
        // The branch head is the `v1.2.0` release, but releases did not
        // matter when it was locked, so the lock records no tag.
        let fixture = git_fixture("branch-at-release", &dep_manifest(DEP, "1.2.0"));
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let branch = repo
            .head()
            .expect("head")
            .shorthand()
            .expect("branch")
            .to_string();
        fixture.require(&format!("branch = \"{branch}\""), "");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.lock().package[0].tag, None);

        let a = path_library(&fixture, "a", "\"^1\"");
        fixture.require(&format!("branch = \"{branch}\""), &a);
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        let lock = fixture.lock();
        assert_eq!(
            lock.package
                .iter()
                .filter(|entry| entry.name == DEP)
                .count(),
            1
        );
        assert_eq!(
            dep_versions(&lock),
            vec![
                ("github.com/example/a".to_string(), "1.2.0".to_string()),
                ("root".to_string(), "1.2.0".to_string())
            ]
        );
    }

    #[test]
    fn locked_tags_are_releases_only_when_a_release_names_them() {
        // `nightly` is at 1.3.0, which no release tag names.
        let fixture = git_fixture("nightly", &dep_manifest(DEP, "1.2.0"));
        fixture.release("nightly", &dep_manifest(DEP, "1.3.0"));
        fixture.require("tag = \"nightly\"", "");
        assert!(fixture.sync(SyncOptions::default()));
        let a = path_library(&fixture, "a", "\"^1\"");
        fixture.require("tag = \"nightly\"", &a);
        fixture.sync_fails_with(SyncOptions::default(), "needs a release");
    }

    #[test]
    fn unversioned_path_overrides_replay_under_locked() {
        let fixture = git_fixture("unversioned-path", &dep_manifest(DEP, "1.2.0"));
        write_manifest(
            &fixture.root.parent().unwrap().join("local-dep"),
            &format!("[package]\nname = \"{DEP}\"\nkind = \"library\"\n"),
        );
        let a = path_library(&fixture, "a", "\"^1\"");
        let b = path_library(&fixture, "b", "\"^2\"");
        root_requiring(&fixture, "{ path = \"../local-dep\" }", &(a + &b));
        assert!(fixture.sync(SyncOptions::default()));
        assert!(fixture.sync(LOCKED), "both edges replay to the override");
    }

    #[test]
    fn stale_lock_versions_are_lock_misses() {
        let fixture = two_lines("stale-version", "^2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        fixture.release("v1.5.0", &dep_manifest(DEP, "1.5.0"));
        // The entry for 1.4.0 claims to be 1.9.0, and `a` now asks for ^1.5.
        fixture.edit_lock(|lock| {
            for entry in &mut lock.package {
                if entry.version.as_deref() == Some("1.4.0") {
                    // Consistent with its tag, so only the manifest tells.
                    entry.version = Some("1.9.0".into());
                    entry.tag = Some("v1.9.0".into());
                }
            }
        });
        let a = fixture.root.parent().unwrap().join("a");
        write_manifest(
            &a,
            &format!(
                "[package]\nname = \"{A}\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = \"^1.5\"\n"
            ),
        );
        fixture.sync_fails_with(LOCKED, "but its manifest declares 1.4.0");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(
            dep_versions(&fixture.lock()),
            vec![
                (A.to_string(), "1.5.0".to_string()),
                ("root".to_string(), "2.1.0".to_string())
            ]
        );
    }

    #[test]
    fn commit_edges_replay_only_to_that_commit() {
        let fixture = git_fixture("commit-edge", &dep_manifest(DEP, "1.2.0"));
        let first = fixture.revision;
        let second = fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.require(&format!("commit = \"{first}\""), "");
        assert!(fixture.sync(SyncOptions::default()));
        // An edited edge claims the locked entry is the second commit.
        fixture.edit_lock(|lock| {
            lock.root.deps.get_mut("dep").unwrap().request = format!("commit:{second}");
        });
        fixture.require(&format!("commit = \"{second}\""), "");
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(fixture.locked_revision(), Some(second.to_string()));
    }

    #[test]
    fn an_unusable_locked_copy_unlocks_only_itself() {
        let fixture = two_lines("unlock-one", "^2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        fixture.release("v1.5.0", &dep_manifest(DEP, "1.5.0"));
        fixture.release("v2.2.0", &dep_manifest(DEP, "2.2.0"));
        fixture.edit_lock(|lock| {
            for entry in &mut lock.package {
                if entry.version.as_deref() == Some("2.1.0") {
                    // Consistent with its tag, so only the manifest tells.
                    entry.version = Some("2.9.0".into());
                    entry.tag = Some("v2.9.0".into());
                }
            }
        });
        assert!(fixture.sync(SyncOptions::default()));
        // Line 2 resolves again; line 1 keeps its lock entry.
        assert_eq!(
            dep_versions(&fixture.lock()),
            vec![
                (A.to_string(), "1.4.0".to_string()),
                ("root".to_string(), "2.2.0".to_string())
            ]
        );
    }

    #[test]
    fn path_overrides_skip_the_releases_only_when_the_lock_holds_no_other_line() {
        // Lock `a`'s `^2` at 2.1.0 through the URL the name implies, as if
        // fetched from it.
        let fixture = two_lines("path-first", "^2", "^2");
        assert!(fixture.sync(SyncOptions::default()));
        let url = super::derive_git_url(DEP).unwrap().to_string();
        fixture.edit_lock(|lock| {
            let mut renamed = std::collections::BTreeMap::new();
            for entry in &mut lock.package {
                if entry.name == DEP {
                    entry.url = Some(url.clone());
                    let node =
                        lockfile::node_from_git(DEP, &url, entry.revision.as_deref().unwrap());
                    renamed.insert(std::mem::replace(&mut entry.node, node.clone()), node);
                }
            }
            for edges in lock
                .package
                .iter_mut()
                .map(|entry| &mut entry.deps)
                .chain([&mut lock.root.deps])
            {
                for edge in edges.values_mut() {
                    if let Some(node) = renamed.get(&edge.node) {
                        edge.node = node.clone();
                    }
                }
            }
        });
        // The root now overrides line 1 and adds `b`, whose `>=1, <3` belongs
        // on line 2 beside `a`. Without the releases it would land on the
        // override; with them (unreachable here) it must not.
        write_manifest(
            &fixture.root.parent().unwrap().join("local-dep"),
            &dep_manifest(DEP, "1.9.0"),
        );
        let b = path_library(&fixture, "b", "\">=1, <3\"");
        root_requiring(
            &fixture,
            "{ path = \"../local-dep\" }",
            &format!("\"{A}\" = {{ path = \"../a\" }}\n{b}"),
        );
        fixture.sync_fails_with(SyncOptions::default(), "cannot reach");
    }

    #[test]
    fn lock_entries_without_a_tree_hash_do_not_replay() {
        let fixture = git_fixture("no-tree-hash", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        fixture.edit_lock(|lock| lock.package[0].tree_hash = None);
        fixture.sync_fails_with(LOCKED, "has no entry for");
    }

    /// A new upstream repository beside the fixture's, with `manifest`
    /// committed and tagged `tag_name`.
    fn upstream_with(fixture: &GitFixture, dir: &str, manifest: &str, tag_name: &str) -> PathBuf {
        let path = fixture.root.parent().unwrap().join(dir);
        std::fs::create_dir_all(&path).expect("upstream");
        let repo = Repository::init(&path).expect("repo");
        let revision = commit_file(&repo, &path, manifest);
        tag(&repo, tag_name, revision);
        path
    }

    /// Commits `manifest` upstream on a new branch `name`, leaving the tags.
    fn branch_with(fixture: &GitFixture, name: &str, manifest: &str) -> Oid {
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let revision = commit_file(&repo, &fixture.upstream, manifest);
        repo.branch(name, &repo.find_commit(revision).expect("commit"), false)
            .expect("branch");
        revision
    }

    #[test]
    fn one_commit_selected_two_ways_still_settles() {
        // The root pins DEP by branch at its v1.2.0 release, which DEP needs
        // to be once `a` (only reached in the second pass) asks for `^1`.
        // DEP's own edge to `q` then moves from the branch selection to the
        // release selection of the same commit: a change, not a cycle.
        const Q: &str = "github.com/example/q";
        const GIT_A: &str = "github.com/example/a";
        let fixture = git_fixture(
            "two-ways",
            &format!(
                "{}\n[require]\n\"{Q}\" = \"^1\"\n",
                dep_manifest(DEP, "1.2.0")
            ),
        );
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let branch = repo
            .head()
            .expect("head")
            .shorthand()
            .expect("branch")
            .to_string();
        let q = upstream_with(&fixture, "q-upstream", &dep_manifest(Q, "1.0.0"), "v1.0.0");
        let a = upstream_with(
            &fixture,
            "a-upstream",
            &format!(
                "{}\n[require]\n\"{DEP}\" = \"^1\"\n",
                dep_manifest(GIT_A, "1.0.0")
            ),
            "v1.0.0",
        );
        fixture.require(
            &format!("branch = \"{branch}\""),
            &format!(
                "\"{Q}\" = {{ version = \"^1\", git = \"{}\" }}\n\"{GIT_A}\" = {{ version = \"^1\", git = \"{}\" }}\n",
                q.display(),
                a.display()
            ),
        );
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
    }

    #[test]
    fn fixed_selections_on_their_own_line_need_no_index() {
        let fixture = git_fixture("fixed-no-index", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        branch_with(&fixture, "two", &dep_manifest(DEP, "2.0.0"));
        let a = path_library(&fixture, "a", "{ branch = \"two\" }");
        fixture.require("version = \"^1.2\"", &a);
        // `^1.2` replays and the branch is on line 2: Git alone suffices.
        let _index = fixture.unreachable_index();
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        assert_eq!(
            fixture
                .lock()
                .package
                .iter()
                .filter(|entry| entry.name == DEP)
                .count(),
            2
        );
    }

    #[test]
    fn fixed_selections_alone_on_a_line_record_only_their_own_tag() {
        // The branch head is the v2.0.0 release, but nothing on line 2 needs
        // a release, so the tag is never checked and not recorded.
        let fixture = git_fixture("fixed-tag", &dep_manifest(DEP, "1.2.0"));
        let two = branch_with(&fixture, "two", &dep_manifest(DEP, "2.0.0"));
        tag(&Repository::open(&fixture.upstream).unwrap(), "v2.0.0", two);
        let a = path_library(&fixture, "a", "{ branch = \"two\" }");
        fixture.require("version = \"^1.2\"", &a);
        assert!(fixture.sync(SyncOptions::default()));
        let lock = fixture.lock();
        let entry = lock
            .package
            .iter()
            .find(|entry| entry.version.as_deref() == Some("2.0.0"))
            .expect("line 2");
        assert_eq!(entry.tag, None);
    }

    #[test]
    fn lock_entries_with_a_malformed_tree_hash_do_not_replay() {
        let fixture = git_fixture("bad-tree-hash", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        fixture.edit_lock(|lock| lock.package[0].tree_hash = Some("tree1:abc".into()));
        fixture.sync_fails_with(LOCKED, "has no entry for");
    }

    #[test]
    fn a_request_for_the_root_package_selects_the_root() {
        // `b` requires the root's own package on its line: that is the root
        // (a cycle), never a second copy fetched from the remote.
        let fixture = git_fixture("root-line", &dep_manifest(DEP, "1.2.0"));
        let b = fixture.root.parent().unwrap().join("b");
        write_manifest(
            &b,
            "[package]\nname = \"github.com/example/b\"\nkind = \"library\"\n\n[require]\n\"github.com/example/root\" = \"^1\"\n",
        );
        write_manifest(
            &fixture.root,
            "[package]\nname = \"github.com/example/root\"\nversion = \"1.1.0\"\nkind = \"executable\"\n\n[require]\n\"github.com/example/b\" = { path = \"../b\" }\n",
        );
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(!ok);
        assert!(!reported.contains("cannot reach"), "{reported}");
    }

    #[test]
    fn conflicts_on_stale_locked_lines_resolve_again() {
        // The branch commit declares 2.0.0, but its edited lock entry says
        // 1.0.0, so it seems to share line 1 with `a`'s tag.
        let fixture = git_fixture("stale-fixed", &dep_manifest(DEP, "1.2.0"));
        branch_with(&fixture, "two", &dep_manifest(DEP, "2.0.0"));
        fixture.require("branch = \"two\"", "");
        assert!(fixture.sync(SyncOptions::default()));
        fixture.edit_lock(|lock| lock.package[0].version = Some("1.0.0".into()));
        let a = path_library(&fixture, "a", "{ tag = \"v1.2.0\" }");
        fixture.require("branch = \"two\"", &a);
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        let lock = fixture.lock();
        let mut versions: Vec<_> = lock
            .package
            .iter()
            .filter(|entry| entry.name == DEP)
            .filter_map(|entry| entry.version.clone())
            .collect();
        versions.sort();
        assert_eq!(versions, ["1.2.0", "2.0.0"]);
    }

    #[test]
    fn missing_refs_of_displaced_parents_are_not_errors() {
        // Pass 1 selects `a` 1.1, whose `x` branch is gone; pass 2 finds that
        // `b` pins `a` 1.0, which needs no `x`.
        const GIT_A: &str = "github.com/example/a";
        const GIT_B: &str = "github.com/example/b";
        const X: &str = "github.com/example/x";
        let fixture = git_fixture("missing-ref", &dep_manifest(DEP, "1.2.0"));
        let a_path = fixture.root.parent().unwrap().join("a-upstream");
        std::fs::create_dir_all(&a_path).unwrap();
        let a = Repository::init(&a_path).unwrap();
        let old = commit_file(&a, &a_path, &dep_manifest(GIT_A, "1.0.0"));
        tag(&a, "v1.0.0", old);
        let new = commit_file(
            &a,
            &a_path,
            &format!(
                "{}\n[require]\n\"{X}\" = {{ branch = \"gone\" }}\n",
                dep_manifest(GIT_A, "1.1.0")
            ),
        );
        tag(&a, "v1.1.0", new);
        let b = upstream_with(
            &fixture,
            "b-upstream",
            &format!(
                "{}\n[require]\n\"{GIT_A}\" = \"=1.0.0\"\n",
                dep_manifest(GIT_B, "1.0.0")
            ),
            "v1.0.0",
        );
        let x = upstream_with(&fixture, "x-upstream", &dep_manifest(X, "1.0.0"), "v1.0.0");
        let git = |name: &str, path: &Path| {
            format!(
                "\"{name}\" = {{ version = \"^1\", git = \"{}\" }}\n",
                path.display()
            )
        };
        write_manifest(
            &fixture.root,
            &format!(
                "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n\n[require]\n{}{}{}",
                git(GIT_A, &a_path),
                git(GIT_B, &b),
                git(X, &x)
            ),
        );
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
    }

    #[test]
    fn tag_selectors_of_one_commit_are_recorded_whoever_asks_first() {
        let fixture = git_fixture("tag-order", &dep_manifest(DEP, "1.2.0"));
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let branch = repo
            .head()
            .expect("head")
            .shorthand()
            .expect("branch")
            .to_string();
        // The root (visited first) asks by branch, `a` by tag.
        let a = path_library(&fixture, "a", "{ tag = \"v1.2.0\" }");
        fixture.require(&format!("branch = \"{branch}\""), &a);
        assert!(fixture.sync(SyncOptions::default()));
        assert_eq!(
            fixture
                .lock()
                .package
                .iter()
                .find(|e| e.name == DEP)
                .unwrap()
                .tag
                .as_deref(),
            Some("v1.2.0")
        );
    }

    #[test]
    fn shortened_lock_revisions_do_not_replay() {
        let fixture = git_fixture("short-revision", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        fixture.edit_lock(|lock| {
            let revision = lock.package[0].revision.clone().unwrap();
            lock.package[0].revision = Some(revision[..8].to_string());
        });
        fixture.sync_fails_with(LOCKED, "has no entry for");
    }

    #[test]
    fn drift_names_the_changed_edge_and_its_copy() {
        let fixture = two_lines("drift-edge", "^2", "^1");
        assert!(fixture.sync(SyncOptions::default()));
        let a = fixture.root.parent().unwrap().join("a");
        write_manifest(
            &a,
            &format!(
                "[package]\nname = \"{A}\"\nkind = \"library\"\n\n[require]\n\"{DEP}\" = \"^1.2\"\n"
            ),
        );
        fixture.sync_fails_with(
            LOCKED,
            &format!("locked {DEP} 1.4.0 through version:^1, now {DEP} 1.4.0 through version:^1.2"),
        );
    }

    #[test]
    fn provisional_conflicts_keep_correct_lock_entries() {
        // DEP's branch is locked at 1.0.0 and has since moved to 2.0.0. In
        // the second pass `a` 1.1 pins DEP's v1.1.0 tag on line 1, a conflict
        // that disappears once `b` displaces `a` to 1.0. The locked branch
        // entry is correct, so it must stay locked.
        const GIT_A: &str = "github.com/example/a";
        const GIT_B: &str = "github.com/example/b";
        let fixture = git_fixture("provisional", &dep_manifest(DEP, "1.0.0"));
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        let branch = repo
            .head()
            .expect("head")
            .shorthand()
            .expect("branch")
            .to_string();
        fixture.require(&format!("branch = \"{branch}\""), "");
        assert!(fixture.sync(SyncOptions::default()));
        let locked = fixture.locked_revision();

        fixture.release("v1.1.0", &dep_manifest(DEP, "1.1.0"));
        commit_file(&repo, &fixture.upstream, &dep_manifest(DEP, "2.0.0"));
        let a_path = fixture.root.parent().unwrap().join("a-upstream");
        std::fs::create_dir_all(&a_path).unwrap();
        let a = Repository::init(&a_path).unwrap();
        let old = commit_file(&a, &a_path, &dep_manifest(GIT_A, "1.0.0"));
        tag(&a, "v1.0.0", old);
        let new = commit_file(
            &a,
            &a_path,
            &format!(
                "{}\n[require]\n\"{DEP}\" = {{ tag = \"v1.1.0\" }}\n",
                dep_manifest(GIT_A, "1.1.0")
            ),
        );
        tag(&a, "v1.1.0", new);
        let b = upstream_with(
            &fixture,
            "b-upstream",
            &format!(
                "{}\n[require]\n\"{GIT_A}\" = \"=1.0.0\"\n",
                dep_manifest(GIT_B, "1.0.0")
            ),
            "v1.0.0",
        );
        let git = |name: &str, path: &Path| {
            format!(
                "\"{name}\" = {{ version = \"^1\", git = \"{}\" }}\n",
                path.display()
            )
        };
        fixture.require(
            &format!("branch = \"{branch}\""),
            &(git(GIT_A, &a_path) + &git(GIT_B, &b)),
        );
        let (ok, reported) = fixture.sync_reporting(SyncOptions::default());
        assert!(ok, "{reported}");
        let lock = fixture.lock();
        let dep = lock
            .package
            .iter()
            .find(|entry| entry.name == DEP)
            .expect("dep");
        assert_eq!(dep.revision, locked);
    }

    fn read(path: &Path) -> String {
        std::fs::read_to_string(path).expect("read")
    }

    fn files(fixture: &GitFixture) -> (String, String) {
        (
            read(&fixture.root.join("package.toml")),
            read(&fixture.root.join("package.lock")),
        )
    }

    fn adding(fixture: &GitFixture, spec: &str) -> crate::package::deps::Addition {
        crate::package::deps::Addition {
            spec: Some(spec.into()),
            git: Some(fixture.upstream.display().to_string()),
            ..Default::default()
        }
    }

    #[test]
    fn added_dependencies_require_their_newest_release() {
        let fixture = git_fixture("add-newest", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        write_manifest(
            &fixture.root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n",
        );
        let printed = crate::package::deps::add(&fixture.root, &adding(&fixture, DEP))
            .ok()
            .expect("add");
        assert_eq!(
            printed,
            [format!("Added {DEP} (^1.3.0)"), format!("+ {DEP} 1.3.0")]
        );
        assert!(
            read(&fixture.root.join("package.toml")).contains("version = \"^1.3.0\""),
            "{}",
            read(&fixture.root.join("package.toml"))
        );
        assert!(fixture.sync(LOCKED), "the manifest and lock agree");
    }

    #[test]
    fn failed_additions_change_nothing() {
        let fixture = git_fixture("add-fails", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let before = files(&fixture);
        // The upstream is DEP, not `other`, so the proposal fails to resolve.
        let result = crate::package::deps::add(
            &fixture.root,
            &adding(&fixture, "github.com/example/other@^1"),
        );
        assert!(result.is_err());
        assert_eq!(files(&fixture), before);
        let staged: Vec<_> = std::fs::read_dir(&fixture.root)
            .expect("root")
            .filter_map(|entry| entry.ok())
            .filter(|entry| entry.file_name().to_string_lossy().ends_with(".tmp"))
            .collect();
        assert!(staged.is_empty(), "{staged:?}");
    }

    #[test]
    fn removed_dependencies_take_their_lock_entries_with_them() {
        let fixture = git_fixture("remove", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let printed = crate::package::deps::remove(&fixture.root, "dep")
            .ok()
            .expect("remove");
        assert_eq!(
            printed,
            [format!("Removed {DEP}"), format!("- {DEP} 1.2.0")]
        );
        assert!(fixture.lock().package.is_empty());
        assert!(!read(&fixture.root.join("package.toml")).contains(DEP));
        assert!(fixture.sync(LOCKED));
        assert!(crate::package::deps::remove(&fixture.root, "dep").is_err());
    }

    #[test]
    fn updates_move_only_the_named_packages() {
        let fixture = git_fixture("update", &dep_manifest(DEP, "1.2.0"));
        const TWO: &str = "github.com/example/two";
        let two = upstream_with(&fixture, "two", &dep_manifest(TWO, "1.0.0"), "v1.0.0");
        fixture.require(
            "version = \"^1.2\"",
            &format!(
                "\"{TWO}\" = {{ version = \"^1\", git = \"{}\" }}\n",
                two.display()
            ),
        );
        assert!(fixture.sync(SyncOptions::default()));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        let repo = Repository::open(&two).expect("two");
        let revision = commit_file(&repo, &two, &dep_manifest(TWO, "1.1.0"));
        tag(&repo, "v1.1.0", revision);
        assert!(fixture.sync(SyncOptions::default()));
        let version = |name: &str| {
            fixture
                .lock()
                .package
                .into_iter()
                .find(|entry| entry.name == name)
                .and_then(|entry| entry.version)
        };
        assert_eq!(
            version(DEP).as_deref(),
            Some("1.2.0"),
            "builds keep the lock"
        );

        let printed = crate::package::deps::update(&fixture.root, &["dep".into()])
            .ok()
            .expect("update");
        assert_eq!(printed, [format!("{DEP} 1.2.0 -> 1.3.0")]);
        assert_eq!(version(TWO).as_deref(), Some("1.0.0"));

        let printed = crate::package::deps::update(&fixture.root, &[])
            .ok()
            .expect("update all");
        assert_eq!(printed, [format!("{TWO} 1.0.0 -> 1.1.0")]);
        assert!(
            crate::package::deps::update(&fixture.root, &[])
                .ok()
                .expect("again")
                .is_empty(),
            "nothing left to update"
        );
        assert!(
            crate::package::deps::update(&fixture.root, &["github.com/example/nope".into()])
                .is_err()
        );
        assert!(fixture.sync(LOCKED));
    }

    /// Holds the project lock while a build of `fixture` starts, replaces
    /// both files with `files` as a dependency command would, then releases
    /// it. Returns whether the build succeeded.
    fn build_behind_a_command(
        fixture: &GitFixture,
        options: SyncOptions,
        files: &(String, String),
    ) -> bool {
        let holder = super::lock_project(&fixture.root).expect("project lock");
        let root = fixture.root.clone();
        let build = std::thread::spawn(move || super::sync_dependencies(root, options).is_ok());
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert!(!build.is_finished(), "the build waits for the project lock");
        std::fs::write(fixture.root.join("package.toml"), &files.0).expect("manifest");
        std::fs::write(fixture.root.join("package.lock"), &files.1).expect("lock");
        drop(holder);
        build.join().expect("build thread")
    }

    #[test]
    fn builds_read_the_files_a_dependency_command_leaves() {
        // A command is changing the root from `^1.3` to `=1.2.0`. Read
        // before it finishes, a locked build would see a request its lock
        // does not record, and a plain one would lock the old request.
        let fixture = git_fixture("project-lock", &dep_manifest(DEP, "1.2.0"));
        fixture.release("v1.3.0", &dep_manifest(DEP, "1.3.0"));
        fixture.require("version = \"=1.2.0\"", "");
        assert!(fixture.sync(SyncOptions::default()));
        let after = files(&fixture);
        for options in [LOCKED, SyncOptions::default()] {
            fixture.require("version = \"^1.3\"", "");
            assert!(build_behind_a_command(&fixture, options, &after));
            assert_eq!(files(&fixture), after, "the build keeps the command's lock");
        }
    }

    #[test]
    fn targeted_updates_keep_the_packages_own_dependencies() {
        // `a` follows DEP's branch `two`. Updating `a` alone selects the same
        // `a` again, whose locked edge to DEP must still replay rather than
        // follow the branch to its new head.
        let fixture = git_fixture("update-keeps-edges", &dep_manifest(DEP, "1.2.0"));
        let locked = branch_with(&fixture, "two", &dep_manifest(DEP, "2.0.0"));
        let a = path_library(&fixture, "a", "{ branch = \"two\" }");
        fixture.require("version = \"^1.2\"", &a);
        assert!(fixture.sync(SyncOptions::default()));
        let repo = Repository::open(&fixture.upstream).expect("upstream");
        repo.set_head("refs/heads/two").expect("checkout two");
        repo.checkout_head(Some(git2::build::CheckoutBuilder::new().force()))
            .expect("checkout");
        commit_file(&repo, &fixture.upstream, &dep_manifest(DEP, "2.1.0"));
        let revisions = |fixture: &GitFixture| {
            let mut revisions: Vec<_> = fixture
                .lock()
                .package
                .into_iter()
                .filter_map(|entry| entry.revision)
                .collect();
            revisions.sort();
            revisions
        };
        let before = revisions(&fixture);
        assert!(before.contains(&locked.to_string()));
        let printed = crate::package::deps::update(&fixture.root, &["a".into()])
            .ok()
            .expect("update");
        assert!(printed.is_empty(), "{printed:?}");
        assert_eq!(revisions(&fixture), before);
    }

    #[test]
    fn newly_required_packages_can_be_updated_before_they_are_locked() {
        let fixture = git_fixture("update-new", &dep_manifest(DEP, "1.2.0"));
        write_manifest(
            &fixture.root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n",
        );
        assert!(fixture.sync(SyncOptions::default()));
        fixture.require("version = \"^1.2\"", "");
        let printed = crate::package::deps::update(&fixture.root, &["dep".into()])
            .ok()
            .expect("update");
        assert_eq!(printed, [format!("+ {DEP} 1.2.0")]);
    }

    #[cfg(unix)]
    #[test]
    fn commands_write_through_symlinks_and_keep_permissions() {
        use std::os::unix::fs::PermissionsExt;
        let fixture = git_fixture("deps-symlink", &dep_manifest(DEP, "1.2.0"));
        assert!(fixture.sync(SyncOptions::default()));
        let manifest = fixture.root.join("package.toml");
        let kept = fixture.root.parent().unwrap().join("kept.toml");
        std::fs::rename(&manifest, &kept).expect("move manifest");
        std::os::unix::fs::symlink(&kept, &manifest).expect("link");
        let lock = fixture.root.join("package.lock");
        std::fs::set_permissions(&lock, std::fs::Permissions::from_mode(0o600)).expect("mode");
        std::fs::write(fixture.root.join(".package.toml.1.tmp"), "stale").expect("stale");
        std::fs::write(fixture.root.join(".package.toml.backup.tmp"), "mine").expect("backup");

        crate::package::deps::remove(&fixture.root, "dep")
            .ok()
            .expect("remove");
        assert!(
            std::fs::symlink_metadata(&manifest)
                .expect("link")
                .file_type()
                .is_symlink()
        );
        assert!(!read(&kept).contains(DEP), "the link's target is edited");
        assert_eq!(
            std::fs::metadata(&lock).expect("lock").permissions().mode() & 0o777,
            0o600
        );
        assert!(
            !fixture.root.join(".package.toml.1.tmp").exists(),
            "files staged by a command that died are removed"
        );
        assert!(
            fixture.root.join(".package.toml.backup.tmp").exists(),
            "other files are left alone"
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_symlinked_lockfile_is_created_through_its_link() {
        let fixture = git_fixture("deps-dangling", &dep_manifest(DEP, "1.2.0"));
        let locks = fixture.root.join("locks");
        std::fs::create_dir_all(&locks).expect("locks");
        let lock = fixture.root.join("package.lock");
        std::os::unix::fs::symlink("locks/app.lock", &lock).expect("link");
        crate::package::deps::update(&fixture.root, &[])
            .ok()
            .expect("update");
        assert!(
            std::fs::symlink_metadata(&lock)
                .expect("link")
                .file_type()
                .is_symlink()
        );
        assert!(read(&locks.join("app.lock")).contains(DEP));
    }

    #[test]
    fn updates_of_packages_nothing_requires_fail_without_a_lock() {
        let fixture = git_fixture("update-typo", &dep_manifest(DEP, "1.2.0"));
        assert!(
            crate::package::deps::update(&fixture.root, &["github.com/example/typo".into()])
                .is_err()
        );
        assert!(
            !fixture.root.join("package.lock").exists(),
            "nothing is written"
        );
    }

    #[test]
    fn release_discovery_waits_for_the_package_cache_lock() {
        let fixture = git_fixture("newest-cache-lock", &dep_manifest(DEP, "1.2.0"));
        std::fs::create_dir_all(&fixture.home).expect("cache home");
        let holder = std::fs::File::create(fixture.home.join("package-cache.lock"))
            .expect("cache lock file");
        holder.lock().expect("hold the cache lock");
        let url = fixture.upstream.display().to_string();
        let newest = std::thread::spawn(move || {
            super::newest_release("example.com/example/dep", &url)
                .ok()
                .flatten()
        });
        std::thread::sleep(std::time::Duration::from_millis(300));
        assert!(
            !newest.is_finished(),
            "listing releases waits for the cache lock"
        );
        drop(holder);
        assert_eq!(
            newest.join().expect("thread"),
            Some(semver::Version::new(1, 2, 0))
        );
    }

    const OFFLINE: SyncOptions = SyncOptions {
        locked: true,
        update_lock: false,
        strict_env: false,
        offline: true,
    };

    /// Runs an offline sync on another thread, failing the test if it waits
    /// for the package cache lock.
    fn offline_sync(fixture: &GitFixture) -> (bool, String) {
        let root = fixture.root.clone();
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            REPORTED.lock().unwrap().clear();
            let ok = super::sync_dependencies(root, OFFLINE).is_ok();
            let reported = std::mem::take(&mut *REPORTED.lock().unwrap()).join("\n");
            let _ = sender.send((ok, reported));
        });
        receiver
            .recv_timeout(std::time::Duration::from_secs(60))
            .expect("an offline sync must not wait for the package cache lock")
    }

    #[test]
    fn offline_syncs_use_only_the_lockfile_and_installed_sources() {
        let fixture = git_fixture("offline", &dep_manifest(DEP, "1.2.0"));
        let (ok, reported) = offline_sync(&fixture);
        assert!(!ok);
        assert!(
            reported.contains("has no lockfile; run `taro build`"),
            "{reported}"
        );
        // It writes nothing into the project, not even the project lock.
        assert!(!fixture.root.join("target").exists());

        assert!(fixture.sync(SyncOptions::default()));
        let lock = read(&fixture.root.join("package.lock"));
        // Installed sources need neither the upstream nor the index.
        let moved = fixture.upstream.with_extension("moved");
        std::fs::rename(&fixture.upstream, &moved).expect("move upstream");
        let _index = fixture.unreachable_index();
        let graph = crate::package::graph::locked(fixture.root.clone())
            .ok()
            .expect("offline graph");
        let installed = fixture.installed_manifest();
        let installed = installed.parent().unwrap().canonicalize().unwrap();
        let [dependency, root] = &graph.packages[..] else {
            panic!("{graph:?}");
        };
        assert_eq!(dependency.name, DEP);
        assert_eq!(dependency.src, installed);
        assert!(!dependency.path_source);
        assert_eq!(root.name, "github.com/example/root");
        assert_eq!(root.src, fixture.root.canonicalize().unwrap());
        assert!(root.path_source);
        assert_eq!(
            root.dependencies.iter().collect::<Vec<_>>(),
            [(&"dep".to_string(), &dependency.identifier)]
        );

        // Missing sources are reported, never fetched, even while a build
        // holds the package cache lock and a dependency command the project
        // lock.
        std::fs::remove_dir_all(&installed).expect("remove install");
        let _build = super::lock_package_cache().expect("cache lock");
        let _command = super::lock_project(&fixture.root).expect("project lock");
        let (ok, reported) = offline_sync(&fixture);
        assert!(!ok);
        assert!(
            reported.contains("not downloaded yet; run `taro build` to fetch them"),
            "{reported}"
        );
        assert!(!installed.exists());
        assert_eq!(read(&fixture.root.join("package.lock")), lock);

        // An out-of-date lockfile is reported, never rewritten.
        write_manifest(
            &fixture.root,
            "[package]\nname = \"github.com/example/root\"\nkind = \"executable\"\n",
        );
        let (ok, reported) = offline_sync(&fixture);
        assert!(!ok);
        assert!(
            reported.contains("is out of date")
                && reported.contains("run `taro build` to update it"),
            "{reported}"
        );
        assert_eq!(read(&fixture.root.join("package.lock")), lock);

        // So is a requirement added by hand that the lockfile lacks, without
        // the command-line flags the user never passed.
        fixture.require("version = \"^1.3\"", "");
        let (ok, reported) = offline_sync(&fixture);
        assert!(!ok);
        assert!(
            reported.contains("has no entry") && reported.contains("run `taro build` to update it"),
            "{reported}"
        );
        assert!(!reported.contains("--locked"), "{reported}");
        assert_eq!(read(&fixture.root.join("package.lock")), lock);
    }
}
