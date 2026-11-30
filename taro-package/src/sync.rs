//! What the index's sync bot applies (`docs/design/package-index.md`
//! sections 5 and 6), and the checks every index commit must pass.
//!
//! The bot never builds or runs package code. For one package it lists the
//! repository's tags, fetches each new release tag shallowly, validates it
//! with [`index::describe`] (the same code clients verify with), and appends
//! its line. `yank/<tag>` tags set `yanked`. Existing lines never change
//! otherwise.

use crate::{git, index};
use git2::{ObjectType, Oid, Repository};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

/// New versions one sync appends at most; the next sync continues.
pub const MAX_NEW_VERSIONS: usize = 32;
/// Bytes one release fetch may download.
pub const MAX_FETCH_BYTES: usize = 64 << 20;

/// The GitHub repository a package name currently resolves to.
#[derive(Debug, Clone)]
pub struct GitHubRepo {
    /// The numeric ID, which survives renames and never moves to another
    /// repository.
    pub id: u64,
    /// `owner/repo` as GitHub spells it now.
    pub full_name: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// The package's index file changed.
    Changed,
    /// The index already matches the repository.
    NoOp,
    /// Nothing can be applied; the messages say why.
    Rejected,
}

impl Outcome {
    pub fn as_str(self) -> &'static str {
        match self {
            Outcome::Changed => "changed",
            Outcome::NoOp => "noop",
            Outcome::Rejected => "rejected",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Report {
    pub outcome: Outcome,
    pub messages: Vec<String>,
}

impl Report {
    fn rejected(message: impl Into<String>) -> Report {
        Report {
            outcome: Outcome::Rejected,
            messages: vec![message.into()],
        }
    }
}

/// A failure worth retrying, such as the network.
#[derive(Debug, Clone)]
pub struct Transient(pub String);

/// Checks that `package` is an indexable name, `github.com/<owner>/<repo>`,
/// spelled in lowercase, and returns `<owner>/<repo>`.
pub fn check_name(package: &str) -> Result<&str, String> {
    let invalid = || {
        format!(
            "'{package}' is not an indexable package name; names are `github.com/<owner>/<repo>` in lowercase"
        )
    };
    let owner_repo = package.strip_prefix("github.com/").ok_or_else(invalid)?;
    let (owner, repo) = owner_repo.split_once('/').ok_or_else(invalid)?;
    let owner_ok = (1..=39).contains(&owner.len())
        && !owner.starts_with('-')
        && owner
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
    let repo_ok = (1..=100).contains(&repo.len())
        && repo != "."
        && repo != ".."
        && !repo.ends_with(".git")
        && repo.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_' | b'.')
        });
    if owner_ok && repo_ok {
        Ok(owner_repo)
    } else {
        Err(invalid())
    }
}

/// The index file of `package`, relative to the index root.
pub fn index_path(package: &str) -> String {
    format!("{package}.json")
}

/// A version without build metadata, which releases never differ by.
fn release_key(version: &semver::Version) -> semver::Version {
    let mut key = version.clone();
    key.build = semver::BuildMetadata::EMPTY;
    key
}

/// A bare repository in the temporary directory, removed on drop.
struct Scratch {
    path: PathBuf,
    repo: Repository,
}

impl Scratch {
    fn new() -> Result<Scratch, Transient> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "taro-index-sync-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&path);
        let repo = Repository::init_bare(&path)
            .map_err(|e| Transient(format!("cannot create a scratch repository: {e}")))?;
        Ok(Scratch { path, repo })
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// One release version and the tags that name it.
struct Release {
    version: semver::Version,
    tag: String,
    commit: Oid,
}

/// Syncs `package` in the index checked out at `index_dir` with the
/// repository at `url` (normally `https://github.com/<owner>/<repo>.git`),
/// which GitHub reports as `repo`. Writes the package's index file when the
/// outcome is [`Outcome::Changed`].
pub fn sync_package(
    index_dir: &Path,
    package: &str,
    repo: &GitHubRepo,
    url: &str,
) -> Result<Report, Transient> {
    let owner_repo = match check_name(package) {
        Ok(owner_repo) => owner_repo,
        Err(e) => return Ok(Report::rejected(e)),
    };
    if !repo.full_name.eq_ignore_ascii_case(owner_repo) {
        return Ok(Report::rejected(format!(
            "this repository is now github.com/{}, so '{package}' is frozen: no versions are added, yanked or unyanked. Publish it under its new name; a maintainer can repair the old one",
            repo.full_name
        )));
    }

    let relative = index_path(package);
    let file = index_dir.join(&relative);
    let existing_text = match std::fs::read_to_string(&file) {
        Ok(text) => Some(text),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(Transient(format!("cannot read {relative}: {e}"))),
    };
    let mut listing = match &existing_text {
        Some(text) => match index::parse_listing(&relative, text) {
            Ok(listing) => listing,
            Err(e) => {
                return Ok(Report::rejected(format!(
                    "{e}; a maintainer must repair the index file"
                )));
            }
        },
        None => index::Listing {
            entries: Vec::new(),
            lines: Vec::new(),
            newer_schema: 0,
        },
    };
    if listing.newer_schema > 0 {
        return Ok(Report::rejected(format!(
            "{relative} has lines in a newer schema than this bot writes; the sync bot needs updating"
        )));
    }
    if let Some(entry) = listing
        .entries
        .iter()
        .find(|entry| entry.repo_id != Some(repo.id))
    {
        return Ok(Report::rejected(format!(
            "'{package}' was published from repository {}, but github.com/{} is now repository {}; it is frozen until a maintainer repairs it",
            entry.repo_id.unwrap_or_default(),
            repo.full_name,
            repo.id
        )));
    }

    let scratch = Scratch::new()?;
    let refs = git::list_remote(&scratch.repo, url).map_err(Transient)?;
    let mut messages = Vec::new();

    // Release tags by version, and yank tags.
    let mut by_version: BTreeMap<semver::Version, Vec<(String, Oid)>> = BTreeMap::new();
    let mut yanks: Vec<semver::Version> = Vec::new();
    for (tag, commit) in &refs.tags {
        if let Some(released) = tag.strip_prefix("yank/") {
            if let Some(version) = git::parse_tag_version(released) {
                yanks.push(release_key(&version));
            }
            continue;
        }
        if tag.contains('/') {
            continue;
        }
        let Some(version) = git::parse_tag_version(tag) else {
            continue;
        };
        if !version.build.is_empty() {
            messages.push(format!(
                "`{tag}` is not indexed: release tags cannot have build metadata"
            ));
            continue;
        }
        by_version
            .entry(version)
            .or_default()
            .push((tag.clone(), *commit));
    }
    let mut releases = Vec::new();
    for (version, mut tags) in by_version {
        tags.sort();
        if tags.iter().any(|(_, commit)| *commit != tags[0].1) {
            let names: Vec<_> = tags.iter().map(|(tag, _)| format!("`{tag}`")).collect();
            messages.push(format!(
                "{} name version {version} but point at different commits; it is not indexed until they agree",
                names.join(" and ")
            ));
            continue;
        }
        // Prefer the `v` spelling, as clients do.
        let (tag, commit) = tags.pop().expect("grouped tags are non-empty");
        releases.push(Release {
            version,
            tag,
            commit,
        });
    }

    // Indexed versions never change, even if their tag moved.
    let indexed: Vec<semver::Version> = listing
        .entries
        .iter()
        .map(|entry| entry.version().map(|v| release_key(&v)))
        .collect::<Result<_, _>>()
        .map_err(|e| Transient(format!("{relative}: {e}")))?;
    for (entry, version) in listing.entries.iter().zip(&indexed) {
        if let Some(release) = releases
            .iter()
            .find(|r| release_key(&r.version) == *version)
            && release.commit.to_string() != entry.commit
        {
            messages.push(format!(
                "`{}` now points at {}; the index keeps {} for version {}",
                release.tag, release.commit, entry.commit, entry.version
            ));
        }
    }

    // New versions, oldest first.
    let mut new: Vec<&Release> = releases
        .iter()
        .filter(|release| !indexed.contains(&release_key(&release.version)))
        .collect();
    new.sort_by(|a, b| a.version.cmp_precedence(&b.version));
    if new.len() > MAX_NEW_VERSIONS {
        messages.push(format!(
            "{} new versions found; this sync adds the oldest {MAX_NEW_VERSIONS}, run another for the rest",
            new.len()
        ));
        new.truncate(MAX_NEW_VERSIONS);
    }
    let mut appended = Vec::new();
    let mut refused = 0;
    for release in new {
        match add_release(index_dir, package, repo, url, &scratch.repo, release)? {
            Ok(entry) => {
                messages.push(format!("added {} (`{}`)", entry.version, entry.tag));
                appended.push(entry);
            }
            Err(reason) => {
                refused += 1;
                messages.push(format!("`{}` is not indexed: {reason}", release.tag));
            }
        }
    }

    // Yanks follow the complete tag listing above.
    let mut flipped = Vec::new();
    for (i, version) in indexed.iter().enumerate() {
        let yanked = yanks.contains(version);
        let entry = &mut listing.entries[i];
        if entry.yanked != yanked {
            entry.yanked = yanked;
            flipped.push(i);
            messages.push(format!(
                "{} {}",
                if yanked { "yanked" } else { "unyanked" },
                entry.version
            ));
        }
    }
    for entry in &mut appended {
        let version = entry.version().map_err(Transient)?;
        if yanks.contains(&release_key(&version)) {
            entry.yanked = true;
            messages.push(format!("yanked {}", entry.version));
        }
    }

    if appended.is_empty() && flipped.is_empty() {
        let outcome = if refused > 0 {
            Outcome::Rejected
        } else if existing_text.is_none() {
            messages.push("no release tags such as `v1.0.0` were found".to_string());
            Outcome::Rejected
        } else {
            messages.push("the index is up to date".to_string());
            Outcome::NoOp
        };
        return Ok(Report { outcome, messages });
    }

    let mut lines: Vec<String> = existing_text
        .as_deref()
        .unwrap_or("")
        .lines()
        .map(str::to_string)
        .collect();
    let encode = |entry: &index::Entry| {
        serde_json::to_string(entry).map_err(|e| Transient(format!("cannot encode a line: {e}")))
    };
    for i in flipped {
        lines[listing.lines[i]] = encode(&listing.entries[i])?;
    }
    for entry in &appended {
        lines.push(encode(entry)?);
    }
    let mut text = lines.join("\n");
    text.push('\n');
    // The result must read back under the client's rules.
    if let Err(e) = index::parse_listing(&relative, &text) {
        return Ok(Report::rejected(format!(
            "the updated index file would be invalid ({e}); nothing was written"
        )));
    }
    if let Some(parent) = file.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| Transient(format!("cannot create {}: {e}", parent.display())))?;
    }
    std::fs::write(&file, text).map_err(|e| Transient(format!("cannot write {relative}: {e}")))?;
    Ok(Report {
        outcome: Outcome::Changed,
        messages,
    })
}

/// Fetches and validates one release. The outer error is transient; the
/// inner one says why the release cannot be indexed.
fn add_release(
    index_dir: &Path,
    package: &str,
    repo: &GitHubRepo,
    url: &str,
    store: &Repository,
    release: &Release,
) -> Result<Result<index::Entry, String>, Transient> {
    let tag_ref = format!("refs/tags/{}", release.tag);
    if let Err(e) = git::fetch_limited(
        store,
        url,
        &format!("+{tag_ref}:{tag_ref}"),
        true,
        Some(MAX_FETCH_BYTES),
    ) {
        if e.code() == git2::ErrorCode::User {
            return Ok(Err(format!(
                "its commit is larger than {} MiB to download",
                MAX_FETCH_BYTES >> 20
            )));
        }
        return Err(Transient(format!("cannot fetch `{}`: {e}", release.tag)));
    }
    let fetched = store
        .find_reference(&tag_ref)
        .and_then(|reference| reference.peel_to_commit())
        .map_err(|e| Transient(format!("cannot read `{}`: {e}", release.tag)))?
        .id();
    if fetched != release.commit {
        return Ok(Err(
            "the tag moved during the sync; request another sync".to_string()
        ));
    }
    let mut entry = match index::describe(store, package, &release.tag) {
        Ok(entry) => entry,
        Err(e) => return Ok(Err(e)),
    };
    for dep in &entry.deps {
        if let Err(e) = check_dependency(index_dir, dep) {
            return Ok(Err(e));
        }
    }
    entry.repo_id = Some(repo.id);
    if let Err(e) = entry.validate() {
        return Ok(Err(format!("its index line {e}")));
    }
    Ok(Ok(entry))
}

/// A dependency must be an indexed package with a published, non-yanked
/// version that satisfies it, so clients can resolve the release.
fn check_dependency(index_dir: &Path, dep: &index::Dependency) -> Result<(), String> {
    let relative = index_path(&dep.name);
    let text = match std::fs::read_to_string(index_dir.join(&relative)) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(format!(
                "its dependency '{}' is not in the index; publish it first",
                dep.name
            ));
        }
        Err(e) => return Err(format!("cannot read {relative}: {e}")),
    };
    let listing = index::parse_listing(&relative, &text)?;
    let req = semver::VersionReq::parse(&dep.req).map_err(|e| {
        format!(
            "its requirement '{}' on '{}' is invalid: {e}",
            dep.req, dep.name
        )
    })?;
    let satisfied = listing
        .entries
        .iter()
        .any(|entry| !entry.yanked && entry.version().is_ok_and(|version| req.matches(&version)));
    if satisfied {
        Ok(())
    } else {
        Err(format!(
            "no published version of its dependency '{}' satisfies {}",
            dep.name, dep.req
        ))
    }
}

/// Checks the index repository at `dir`, as committed at `HEAD`: every file
/// under `github.com/` is a package file (mode `100644`) that clients can
/// read, each package keeps one `repo_id`, and, compared with `base`, lines
/// are only appended or have `yanked` changed and no package file is
/// removed. Returns the problems found.
pub fn check_index(dir: &Path, base: Option<&str>) -> Result<Vec<String>, String> {
    let repo =
        Repository::open(dir).map_err(|e| format!("cannot open '{}': {e}", dir.display()))?;
    let head = repo
        .head()
        .and_then(|head| head.peel_to_tree())
        .map_err(|e| format!("cannot read HEAD: {e}"))?;
    let files = package_files(&repo, &head)?;
    let mut problems = Vec::new();
    for (path, file) in &files {
        let name = path.strip_suffix(".json").unwrap_or(path);
        if !path.ends_with(".json") || check_name(name).is_err() {
            problems.push(format!(
                "{path} is not a package file such as `github.com/<owner>/<repo>.json`"
            ));
            continue;
        }
        if file.mode != 0o100644 {
            problems.push(format!(
                "{path} has mode {:o}; package files must be 100644, or clients refuse them",
                file.mode
            ));
            continue;
        }
        let Some(text) = &file.text else {
            problems.push(format!("{path} is not UTF-8"));
            continue;
        };
        match index::parse_listing(path, text) {
            Ok(listing) => {
                let mut ids = listing.entries.iter().map(|entry| entry.repo_id);
                if let Some(first) = ids.next()
                    && ids.any(|id| id != first)
                {
                    problems.push(format!("{path} lists more than one repo_id"));
                }
            }
            Err(e) => problems.push(e),
        }
    }
    if let Some(base) = base {
        let base_tree = repo
            .revparse_single(base)
            .and_then(|object| object.peel_to_tree())
            .map_err(|e| format!("cannot read the base {base}: {e}"))?;
        for (path, old) in package_files(&repo, &base_tree)? {
            let Some(new) = files.get(&path) else {
                problems.push(format!(
                    "{path} was removed; package files are never removed"
                ));
                continue;
            };
            if let (Some(old), Some(new)) = (&old.text, &new.text)
                && let Err(e) = appended_only(old, new)
            {
                problems.push(format!("{path}: {e}"));
            }
        }
    }
    Ok(problems)
}

struct IndexFile {
    mode: u32,
    text: Option<String>,
}

/// Every blob under `github.com/` in `tree`, by path.
fn package_files(
    repo: &Repository,
    tree: &git2::Tree,
) -> Result<BTreeMap<String, IndexFile>, String> {
    let mut files = BTreeMap::new();
    let Some(entry) = tree.get_name("github.com") else {
        return Ok(files);
    };
    let mut pending = vec![(
        "github.com".to_string(),
        entry.id(),
        entry.kind(),
        entry.filemode() as u32,
    )];
    while let Some((path, id, kind, mode)) = pending.pop() {
        match kind {
            Some(ObjectType::Tree) => {
                let tree = repo
                    .find_tree(id)
                    .map_err(|e| format!("cannot read {path}: {e}"))?;
                for child in tree.iter() {
                    let name = String::from_utf8_lossy(child.name_bytes()).into_owned();
                    pending.push((
                        format!("{path}/{name}"),
                        child.id(),
                        child.kind(),
                        child.filemode() as u32,
                    ));
                }
            }
            Some(ObjectType::Blob) => {
                let blob = repo
                    .find_blob(id)
                    .map_err(|e| format!("cannot read {path}: {e}"))?;
                let text = std::str::from_utf8(blob.content()).ok().map(str::to_string);
                files.insert(path, IndexFile { mode, text });
            }
            _ => {
                files.insert(path, IndexFile { mode, text: None });
            }
        }
    }
    Ok(files)
}

/// Whether `new` keeps every line of `old` in place, changing at most
/// `yanked`, with any new lines after them.
fn appended_only(old: &str, new: &str) -> Result<(), String> {
    let old: Vec<&str> = old.lines().collect();
    let new: Vec<&str> = new.lines().collect();
    for (number, line) in old.iter().enumerate() {
        let Some(changed) = new.get(number) else {
            return Err(format!("line {} was removed", number + 1));
        };
        if line == changed {
            continue;
        }
        let without_yanked = |line: &str| {
            serde_json::from_str::<serde_json::Value>(line)
                .ok()
                .and_then(|mut value| {
                    value.as_object_mut()?.remove("yanked")?.as_bool()?;
                    Some(value)
                })
        };
        match (without_yanked(line), without_yanked(changed)) {
            (Some(a), Some(b)) if a == b => {}
            _ => {
                return Err(format!(
                    "line {} changed; lines are append-only except `yanked`",
                    number + 1
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{GitHubRepo, Outcome, Report, check_index, check_name, sync_package};
    use crate::{index, test_support::TempDir};
    use git2::{Oid, Repository, Signature};
    use std::path::{Path, PathBuf};

    const PACKAGE: &str = "github.com/example/dep";

    fn manifest(package: &str, version: &str, require: &str) -> String {
        format!(
            "[package]\nname = \"{package}\"\nversion = \"{version}\"\nkind = \"library\"\n{require}"
        )
    }

    fn signature() -> Signature<'static> {
        Signature::now("Taro Test", "taro@example.com").unwrap()
    }

    /// Commits the whole working tree of `repo`.
    fn commit_all(repo: &Repository, message: &str) -> Oid {
        let mut index = repo.index().unwrap();
        index
            .add_all(["*"], git2::IndexAddOption::DEFAULT, None)
            .unwrap();
        index.update_all(["*"], None).unwrap();
        index.write().unwrap();
        let tree = repo.find_tree(index.write_tree().unwrap()).unwrap();
        let parents: Vec<_> = repo
            .head()
            .ok()
            .map(|head| head.peel_to_commit().unwrap())
            .into_iter()
            .collect();
        let parents: Vec<_> = parents.iter().collect();
        repo.commit(
            Some("HEAD"),
            &signature(),
            &signature(),
            message,
            &tree,
            &parents,
        )
        .unwrap()
    }

    struct Fixture {
        _workspace: TempDir,
        upstream: PathBuf,
        index: PathBuf,
        repo: GitHubRepo,
    }

    fn fixture(label: &str) -> Fixture {
        let workspace = TempDir::new(label);
        let upstream = workspace.join("upstream");
        let index = workspace.join("index");
        std::fs::create_dir_all(&upstream).unwrap();
        std::fs::create_dir_all(&index).unwrap();
        Repository::init(&upstream).unwrap();
        Fixture {
            upstream,
            index,
            repo: GitHubRepo {
                id: 7,
                full_name: "Example/Dep".into(),
            },
            _workspace: workspace,
        }
    }

    impl Fixture {
        fn upstream(&self) -> Repository {
            Repository::open(&self.upstream).unwrap()
        }

        /// Commits `package.toml` upstream and tags the commit `tag`.
        fn release(&self, tag: &str, manifest: &str) -> Oid {
            std::fs::write(self.upstream.join("package.toml"), manifest).unwrap();
            let repo = self.upstream();
            let commit = commit_all(&repo, tag);
            self.tag(tag, commit);
            commit
        }

        fn tag(&self, tag: &str, commit: Oid) {
            let repo = self.upstream();
            let object = repo.find_object(commit, None).unwrap();
            repo.tag(tag, &object, &signature(), tag, true).unwrap();
        }

        fn sync(&self) -> Report {
            sync_package(
                &self.index,
                PACKAGE,
                &self.repo,
                self.upstream.to_str().unwrap(),
            )
            .expect("no transient failure")
        }

        fn file(&self) -> PathBuf {
            self.index.join(format!("{PACKAGE}.json"))
        }

        fn listing(&self) -> index::Listing {
            let text = std::fs::read_to_string(self.file()).unwrap();
            index::parse_listing("dep.json", &text).unwrap()
        }

        fn versions(&self) -> Vec<(String, bool)> {
            self.listing()
                .entries
                .into_iter()
                .map(|entry| (entry.version, entry.yanked))
                .collect()
        }
    }

    fn mentions(report: &Report, needle: &str) -> bool {
        report
            .messages
            .iter()
            .any(|message| message.contains(needle))
    }

    /// A valid index line for another package, with made-up hashes.
    fn other_line(version: &str, yanked: bool) -> String {
        serde_json::to_string(&index::Entry {
            schema: index::schema(),
            version: version.into(),
            tag: format!("v{version}"),
            commit: "1".repeat(40),
            tree_hash: format!("tree1:{}", "2".repeat(64)),
            deps: Vec::new(),
            repo_id: Some(9),
            yanked,
        })
        .unwrap()
    }

    #[test]
    fn names_are_lowercase_github_repositories() {
        assert_eq!(check_name("github.com/acme/http").unwrap(), "acme/http");
        assert!(check_name("github.com/acme/http.rs").is_ok());
        for bad in [
            "github.com/Acme/http",
            "gitlab.com/acme/http",
            "github.com/acme",
            "github.com/acme/http/sub",
            "github.com/-acme/http",
            "github.com/acme/..",
            "github.com/acme/http.git",
        ] {
            assert!(check_name(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn first_syncs_append_releases_oldest_first_with_the_repo_id() {
        let fixture = fixture("bot-first");
        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        let listing = fixture.listing();
        let versions: Vec<_> = listing.entries.iter().map(|e| e.version.as_str()).collect();
        assert_eq!(versions, ["1.0.0", "1.1.0"]);
        assert!(listing.entries.iter().all(|e| e.repo_id == Some(7)));
        let expected = index::describe(&fixture.upstream(), PACKAGE, "v1.0.0").unwrap();
        assert_eq!(listing.entries[0].tree_hash, expected.tree_hash);

        let again = fixture.sync();
        assert_eq!(again.outcome, Outcome::NoOp, "{again:?}");
    }

    #[test]
    fn renamed_or_replaced_repositories_are_frozen() {
        let mut fixture = fixture("bot-frozen");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));

        fixture.repo.full_name = "someone/dep".into();
        let renamed = fixture.sync();
        assert_eq!(renamed.outcome, Outcome::Rejected);
        assert!(mentions(&renamed, "frozen"), "{renamed:?}");

        fixture.repo = GitHubRepo {
            id: 8,
            full_name: "example/dep".into(),
        };
        let replaced = fixture.sync();
        assert_eq!(replaced.outcome, Outcome::Rejected);
        assert!(mentions(&replaced, "frozen"), "{replaced:?}");
        assert_eq!(fixture.versions().len(), 1, "nothing was added");
    }

    #[test]
    fn moved_tags_never_change_indexed_lines() {
        let fixture = fixture("bot-moved");
        let original = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        let before = std::fs::read_to_string(fixture.file()).unwrap();
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", "# moved\n"));
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::NoOp, "{report:?}");
        assert!(mentions(&report, "now points at"), "{report:?}");
        assert_eq!(std::fs::read_to_string(fixture.file()).unwrap(), before);
        assert_eq!(fixture.listing().entries[0].commit, original.to_string());
    }

    #[test]
    fn spellings_of_one_version_must_agree() {
        let fixture = fixture("bot-spellings");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        fixture.release("1.0.0", &manifest(PACKAGE, "1.0.0", "# other\n"));
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected, "{report:?}");
        assert!(
            mentions(&report, "point at different commits"),
            "{report:?}"
        );
        assert!(!fixture.file().exists());
    }

    #[test]
    fn invalid_releases_are_reported_and_valid_ones_still_added() {
        let fixture = fixture("bot-invalid");
        fixture.release("v1.0.0", &manifest(PACKAGE, "0.9.0", ""));
        let rejected = fixture.sync();
        assert_eq!(rejected.outcome, Outcome::Rejected, "{rejected:?}");
        assert!(
            mentions(&rejected, "says it is version 0.9.0"),
            "{rejected:?}"
        );

        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        let partial = fixture.sync();
        assert_eq!(partial.outcome, Outcome::Changed, "{partial:?}");
        assert!(mentions(&partial, "`v1.0.0` is not indexed"), "{partial:?}");
        assert_eq!(fixture.versions(), [("1.1.0".to_string(), false)]);
    }

    #[test]
    fn dependencies_must_have_a_published_version() {
        let fixture = fixture("bot-deps");
        let require = "\n[require]\n\"github.com/example/io\" = \"^1\"\n";
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", require));
        let missing = fixture.sync();
        assert_eq!(missing.outcome, Outcome::Rejected);
        assert!(mentions(&missing, "is not in the index"), "{missing:?}");

        let io = fixture.index.join("github.com/example/io.json");
        std::fs::create_dir_all(io.parent().unwrap()).unwrap();
        std::fs::write(&io, other_line("1.0.0", true) + "\n").unwrap();
        let yanked = fixture.sync();
        assert_eq!(yanked.outcome, Outcome::Rejected);
        assert!(
            mentions(&yanked, "no published version of its dependency"),
            "{yanked:?}"
        );

        std::fs::write(&io, other_line("1.0.0", false) + "\n").unwrap();
        let published = fixture.sync();
        assert_eq!(published.outcome, Outcome::Changed, "{published:?}");
        assert_eq!(
            fixture.listing().entries[0].deps[0].name,
            "github.com/example/io"
        );
    }

    #[test]
    fn yank_tags_yank_and_deleting_them_unyanks() {
        let fixture = fixture("bot-yank");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        let before: Vec<String> = std::fs::read_to_string(fixture.file())
            .unwrap()
            .lines()
            .map(str::to_string)
            .collect();

        fixture.tag("yank/v1.0.0", commit);
        let yank = fixture.sync();
        assert_eq!(yank.outcome, Outcome::Changed, "{yank:?}");
        assert_eq!(
            fixture.versions(),
            [("1.0.0".to_string(), true), ("1.1.0".to_string(), false)]
        );
        let after = std::fs::read_to_string(fixture.file()).unwrap();
        assert_eq!(
            after.lines().nth(1).unwrap(),
            before[1],
            "other lines are untouched"
        );

        fixture.upstream().tag_delete("yank/v1.0.0").unwrap();
        let unyank = fixture.sync();
        assert_eq!(unyank.outcome, Outcome::Changed, "{unyank:?}");
        assert!(mentions(&unyank, "unyanked 1.0.0"));
        assert_eq!(
            std::fs::read_to_string(fixture.file())
                .unwrap()
                .lines()
                .collect::<Vec<_>>(),
            before
        );
    }

    #[test]
    fn files_with_newer_schemas_are_left_to_a_newer_bot() {
        let fixture = fixture("bot-schema");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        std::fs::create_dir_all(fixture.file().parent().unwrap()).unwrap();
        std::fs::write(fixture.file(), "{\"schema\":2}\n").unwrap();
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected);
        assert!(mentions(&report, "newer schema"), "{report:?}");
    }

    #[test]
    fn repositories_without_releases_are_rejected() {
        let fixture = fixture("bot-empty");
        std::fs::write(
            fixture.upstream.join("package.toml"),
            manifest(PACKAGE, "1.0.0", ""),
        )
        .unwrap();
        let repo = fixture.upstream();
        let commit = commit_all(&repo, "no tags");
        fixture.tag("release-candidate", commit);
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected);
        assert!(mentions(&report, "no release tags"), "{report:?}");
    }

    /// An index repository with `files` committed.
    fn index_repo(dir: &Path, files: &[(&str, String)]) -> (Repository, Oid) {
        let repo = Repository::init(dir).unwrap();
        for (path, text) in files {
            let path = dir.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let commit = commit_all(&repo, "index");
        (repo, commit)
    }

    #[test]
    fn index_checks_accept_valid_files_and_appends() {
        let dir = TempDir::new("check-valid");
        let line = other_line("1.0.0", false);
        let (repo, base) = index_repo(
            &dir,
            &[
                ("README.md", "readme".into()),
                ("github.com/example/io.json", format!("{line}\n")),
            ],
        );
        assert_eq!(check_index(&dir, None).unwrap(), Vec::<String>::new());

        let yanked = other_line("1.0.0", true);
        std::fs::write(
            dir.join("github.com/example/io.json"),
            format!("{yanked}\n{}\n", other_line("1.1.0", false)),
        )
        .unwrap();
        commit_all(&repo, "yank and append");
        let base = base.to_string();
        assert_eq!(
            check_index(&dir, Some(&base)).unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn index_checks_reject_rewrites_removals_and_bad_files() {
        let dir = TempDir::new("check-invalid");
        let (repo, base) = index_repo(
            &dir,
            &[
                (
                    "github.com/example/io.json",
                    format!("{}\n", other_line("1.0.0", false)),
                ),
                (
                    "github.com/example/fs.json",
                    format!("{}\n", other_line("1.0.0", false)),
                ),
            ],
        );
        let base = base.to_string();
        // Rewrite a line, remove a file, add a misplaced file and an
        // executable package file.
        std::fs::write(
            dir.join("github.com/example/io.json"),
            format!("{}\n", other_line("2.0.0", false)),
        )
        .unwrap();
        std::fs::remove_file(dir.join("github.com/example/fs.json")).unwrap();
        std::fs::write(
            dir.join("github.com/example/Upper.json"),
            format!("{}\n", other_line("1.0.0", false)),
        )
        .unwrap();
        let exec = dir.join("github.com/example/exec.json");
        std::fs::write(&exec, format!("{}\n", other_line("1.0.0", false))).unwrap();
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&exec, std::fs::Permissions::from_mode(0o755)).unwrap();
        commit_all(&repo, "bad");

        let problems = check_index(&dir, Some(&base)).unwrap().join("\n");
        assert!(problems.contains("io.json: line 1 changed"), "{problems}");
        assert!(problems.contains("fs.json was removed"), "{problems}");
        assert!(
            problems.contains("Upper.json is not a package file"),
            "{problems}"
        );
        assert!(problems.contains("exec.json has mode 100755"), "{problems}");
    }
}
