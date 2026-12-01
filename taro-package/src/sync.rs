//! What the index's sync bot applies (`docs/design/package-index.md`
//! sections 5 and 6), and the checks every index commit must pass.
//!
//! The bot never builds or runs package code. For one package it lists the
//! repository's tags, fetches each new release tag shallowly, validates it
//! with [`index::describe`] (the same code clients verify with), and appends
//! its line, newest version first. `yank/<tag>` tags set `yanked`. Existing lines never change
//! otherwise.

use crate::{git, index, tree};
use git2::{ObjectType, Oid, Repository};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

/// A repository's tags: name to the commit it peels to, or None for a tag
/// on anything else.
pub type Tags = BTreeMap<String, Option<Oid>>;

/// How much work one sync may do for a package. The next sync continues
/// where it stopped.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// New versions one sync appends.
    pub added: usize,
    /// New release tags one sync examines, valid or not. Tags are examined
    /// newest first, so old tags that never validate (such as tags from
    /// before a repository used Taro) cannot hide new releases.
    pub examined: usize,
    /// Bytes one release fetch may download.
    pub fetch_bytes: usize,
    /// Files one release may contain.
    pub files: usize,
    /// Uncompressed bytes of one release's files, all of which are read to
    /// hash it.
    pub file_bytes: u64,
    /// Time after which a sync examines no more tags and writes what it has,
    /// well inside the drain's per-package timeout.
    pub time: std::time::Duration,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            added: 32,
            examined: 128,
            fetch_bytes: 64 << 20,
            files: 20_000,
            file_bytes: 256 << 20,
            time: std::time::Duration::from_secs(240),
        }
    }
}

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
///
/// `tags` is the repository's complete tag listing as GitHub reports it for
/// `repo.id`. The URL names the repository, which may briefly resolve
/// elsewhere, so the listing alone decides which releases and yanks exist;
/// the URL only supplies objects, each checked against the commit listed
/// for its tag.
pub fn sync_package(
    index_dir: &Path,
    package: &str,
    repo: &GitHubRepo,
    url: &str,
    tags: &Tags,
    limits: Limits,
) -> Result<Report, Transient> {
    let started = std::time::Instant::now();
    let owner_repo = match check_name(package) {
        Ok(owner_repo) => owner_repo,
        Err(e) => return Ok(Report::rejected(e)),
    };
    let mut loaded = match load(index_dir, package) {
        Ok(loaded) => loaded,
        Err(report) => return Ok(report),
    };
    let blocked = match read_blocked(index_dir) {
        Ok(blocked) => blocked,
        Err(e) => {
            return Ok(Report::rejected(format!(
                "{e}; a maintainer must repair {BLOCKED_FILE}"
            )));
        }
    };
    let mut messages = Vec::new();
    // Maintainer blocks need nothing from the repository, so they apply even
    // when the sync stops below.
    let mut flipped = apply_blocks(&mut loaded.listing, &blocked, package, &mut messages);

    if !repo.full_name.eq_ignore_ascii_case(owner_repo) {
        return stop(&loaded, &flipped, messages, format!(
            "this repository is now github.com/{}, so '{package}' is frozen: no versions are added, yanked or unyanked. Publish it under its new name; a maintainer can repair the old one",
            repo.full_name
        ));
    }
    if let Some(entry) = loaded
        .listing
        .entries
        .iter()
        .find(|entry| entry.repo_id != Some(repo.id))
    {
        let reason = format!(
            "'{package}' was published from repository {}, but github.com/{} is now repository {}; it is frozen until a maintainer repairs it",
            entry.repo_id.unwrap_or_default(),
            repo.full_name,
            repo.id
        );
        return stop(&loaded, &flipped, messages, reason);
    }
    if blocked.packages.iter().any(|name| name == package) {
        return stop(&loaded, &flipped, messages, format!(
            "'{package}' is blocked by the index maintainers ({BLOCKED_FILE}); nothing is added, yanked or unyanked"
        ));
    }
    let is_blocked = |version: &semver::Version| blocked.blocks(package, version);
    let relative = loaded.relative.clone();

    let scratch = Scratch::new()?;

    // Release tags by version, and yank tags.
    let mut by_version: BTreeMap<semver::Version, Vec<(String, Option<Oid>)>> = BTreeMap::new();
    // `yank/<tag>` yanks the version indexed from exactly `<tag>`. Only the
    // name counts: whatever it points at, a present yank tag is a yank.
    let mut yanks: Vec<&str> = Vec::new();
    // Versions whose tags cannot be released as they stand.
    let mut unusable = Vec::new();
    for (tag, commit) in tags {
        if let Some(released) = tag.strip_prefix("yank/") {
            yanks.push(released);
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
            unusable.push(version);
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
        if let Some((tag, _)) = tags.iter().find(|(_, commit)| commit.is_none()) {
            messages.push(format!(
                "`{tag}` does not point at a commit; version {version} is not indexed until it does"
            ));
            unusable.push(version);
            continue;
        }
        if tags.iter().any(|(_, commit)| *commit != tags[0].1) {
            let names: Vec<_> = tags.iter().map(|(tag, _)| format!("`{tag}`")).collect();
            messages.push(format!(
                "{} name version {version} but point at different commits; it is not indexed until they agree",
                names.join(" and ")
            ));
            unusable.push(version);
            continue;
        }
        // Prefer the `v` spelling, as clients do.
        let (tag, commit) = tags.pop().expect("grouped tags are non-empty");
        releases.push(Release {
            version,
            tag,
            commit: commit.expect("checked above"),
        });
    }

    // Indexed versions never change, even if their tag moved.
    let indexed: Vec<semver::Version> = loaded
        .listing
        .entries
        .iter()
        .map(|entry| entry.version().map(|v| release_key(&v)))
        .collect::<Result<_, _>>()
        .map_err(|e| Transient(format!("{relative}: {e}")))?;
    for (entry, version) in loaded.listing.entries.iter().zip(&indexed) {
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

    // Yanks follow the complete tag listing, before any download can fail.
    for (i, version) in indexed.iter().enumerate() {
        let entry = &mut loaded.listing.entries[i];
        // Blocked versions stay yanked whatever the tags say.
        let yanked = yanks.contains(&entry.tag.as_str()) || is_blocked(version);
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

    // New versions, newest first.
    let mut new: Vec<&Release> = Vec::new();
    for release in &releases {
        if indexed.contains(&release_key(&release.version)) {
            continue;
        }
        if is_blocked(&release.version) {
            messages.push(format!(
                "`{}` is not indexed: the index maintainers blocked version {}",
                release.tag, release.version
            ));
            unusable.push(release.version.clone());
            continue;
        }
        new.push(release);
    }
    new.sort_by(|a, b| b.version.cmp_precedence(&a.version));
    let mut appended = Vec::new();
    // A new version that cannot be indexed is a refusal, so the request
    // does not close as up to date.
    let mut refused = unusable
        .iter()
        .filter(|version| !indexed.contains(&release_key(version)))
        .count();
    for (examined, release) in new.iter().enumerate() {
        let left = new.len() - examined;
        let listed: Vec<String> = new[examined..]
            .iter()
            .take(8)
            .map(|release| format!("`{}`", release.tag))
            .collect();
        let listed = format!(
            "{}{}",
            listed.join(", "),
            if left > listed.len() { ", ..." } else { "" }
        );
        if appended.len() == limits.added {
            messages.push(format!(
                "{left} older tags are left for the next sync ({listed}); request another sync for them"
            ));
            break;
        }
        if examined == limits.examined || started.elapsed() > limits.time {
            messages.push(format!(
                "{left} older tags were not examined ({listed}). Each sync examines new tags newest first and stops after {} tags or {} seconds, so request another sync; if these stay unexamined, delete newer tags that will never be releases",
                limits.examined,
                limits.time.as_secs()
            ));
            break;
        }
        let deadline = started + limits.time;
        let added = match add_release(index_dir, package, repo, url, &scratch.repo, release, limits, deadline) {
            Ok(added) => added,
            // Nothing is lost by stopping: keep what was validated and
            // leave the rest for the next sync.
            Err(Transient(e)) if !appended.is_empty() || !flipped.is_empty() => {
                messages.push(format!(
                    "{e}; request another sync for `{}` and the {} older tags after it",
                    release.tag,
                    left - 1
                ));
                break;
            }
            Err(e) => return Err(e),
        };
        match added {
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

    for entry in &mut appended {
        if yanks.contains(&entry.tag.as_str()) {
            entry.yanked = true;
            messages.push(format!("yanked {}", entry.version));
        }
    }
    let tags: Vec<&str> = loaded
        .listing
        .entries
        .iter()
        .chain(&appended)
        .map(|entry| entry.tag.as_str())
        .collect();
    for yank in &yanks {
        if !tags.contains(yank) {
            messages.push(format!(
                "`yank/{yank}` names no indexed tag; to yank a version, tag `yank/<its release tag>`"
            ));
        }
    }

    if appended.is_empty() && flipped.is_empty() {
        let outcome = if refused > 0 {
            Outcome::Rejected
        } else if loaded.existing_text.is_none() {
            messages.push("no release tags such as `v1.0.0` were found".to_string());
            Outcome::Rejected
        } else {
            messages.push("the index is up to date".to_string());
            Outcome::NoOp
        };
        return Ok(Report { outcome, messages });
    }

    write_listing(&loaded, &flipped, &appended, messages)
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
    limits: Limits,
    deadline: std::time::Instant,
) -> Result<Result<index::Entry, String>, Transient> {
    let tag_ref = format!("refs/tags/{}", release.tag);
    match git::fetch_limited(
        store,
        url,
        &format!("+{tag_ref}:{tag_ref}"),
        true,
        Some(limits.fetch_bytes),
        Some(deadline),
    ) {
        Ok(()) => {}
        Err(git::FetchError::TooLarge) => {
            return Ok(Err(format!(
                "its commit is larger than {} MiB to download",
                limits.fetch_bytes >> 20
            )));
        }
        Err(e) => return Err(Transient(format!("cannot fetch `{}`: {e}", release.tag))),
    }
    let reference = store
        .find_reference(&tag_ref)
        .map_err(|e| Transient(format!("cannot read `{}`: {e}", release.tag)))?;
    let Ok(fetched) = reference.peel_to_commit().map(|commit| commit.id()) else {
        return Ok(Err("the tag does not point at a commit".to_string()));
    };
    if fetched != release.commit {
        return Ok(Err(
            "the tag moved during the sync; request another sync".to_string()
        ));
    }
    if let Err(e) = check_size(store, fetched, limits) {
        return Ok(Err(e));
    }
    let mut entry = match index::describe(store, package, &release.tag) {
        Ok(entry) => entry,
        Err(e) => return Ok(Err(e)),
    };
    let taro = match entry.taro() {
        Ok(Some(taro)) => taro,
        Ok(None) => return Ok(Err(missing_taro(None))),
        Err(e) => return Ok(Err(format!("its index line {e}"))),
    };
    for dep in &entry.deps {
        if let Err(e) = check_dependency(index_dir, dep, &taro) {
            return Ok(Err(e));
        }
    }
    entry.repo_id = Some(repo.id);
    if let Err(e) = entry.validate() {
        return Ok(Err(format!("its index line {e}")));
    }
    Ok(Ok(entry))
}

/// The maintainers' block list at the index root. Each line is a package
/// name, which freezes the package, or a name and a version, which keeps that
/// version yanked and never adds it. `#` starts a comment.
pub const BLOCKED_FILE: &str = "blocked.txt";

#[derive(Debug, Default)]
pub struct Blocked {
    pub packages: Vec<String>,
    pub versions: Vec<(String, semver::Version)>,
}

impl Blocked {
    /// Whether the maintainers blocked `version` of `package`.
    pub fn blocks(&self, package: &str, version: &semver::Version) -> bool {
        self.versions
            .iter()
            .any(|(name, blocked)| name == package && release_key(blocked) == release_key(version))
    }
}

pub fn parse_blocked(text: &str) -> Result<Blocked, String> {
    let mut blocked = Blocked::default();
    for (number, line) in text.lines().enumerate() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let location = format!("{BLOCKED_FILE}:{}", number + 1);
        let mut words = line.split_whitespace();
        let name = words.next().unwrap_or_default();
        check_name(name).map_err(|e| format!("{location}: {e}"))?;
        match (words.next(), words.next()) {
            (None, _) => blocked.packages.push(name.to_string()),
            (Some(version), None) => {
                let version = semver::Version::parse(version)
                    .map_err(|e| format!("{location}: '{version}' is not a version: {e}"))?;
                blocked.versions.push((name.to_string(), version));
            }
            _ => {
                return Err(format!(
                    "{location}: write a package name, optionally followed by one version"
                ));
            }
        }
    }
    Ok(blocked)
}

fn read_blocked(index_dir: &Path) -> Result<Blocked, String> {
    match read_package_file(index_dir, BLOCKED_FILE)? {
        Some(text) => parse_blocked(&text),
        None => Ok(Blocked::default()),
    }
}

/// A package's index file as read for a sync.
struct Loaded {
    relative: String,
    file: PathBuf,
    existing_text: Option<String>,
    listing: index::Listing,
}

/// Reads `package`'s index file. Faults only a maintainer can repair are
/// returned as rejections.
fn load(index_dir: &Path, package: &str) -> Result<Loaded, Report> {
    let relative = index_path(package);
    let file = index_dir.join(&relative);
    let existing_text = read_package_file(index_dir, &relative)
        .map_err(|e| Report::rejected(format!("{e}; a maintainer must repair the index")))?;
    let listing = match &existing_text {
        Some(text) => index::parse_listing(&relative, text).map_err(|e| {
            Report::rejected(format!("{e}; a maintainer must repair the index file"))
        })?,
        None => index::Listing {
            entries: Vec::new(),
            lines: Vec::new(),
            newer_schema: 0,
        },
    };
    if listing.newer_schema > 0 {
        return Err(Report::rejected(format!(
            "{relative} has lines in a newer schema than this bot writes; the sync bot needs updating"
        )));
    }
    if let Some(text) = &existing_text
        && let Some(number) = non_canonical_line(text, &listing)
    {
        return Err(Report::rejected(format!(
            "line {} of {relative} is not written the way the sync bot writes lines; a maintainer must repair the file",
            number + 1
        )));
    }
    Ok(Loaded {
        relative,
        file,
        existing_text,
        listing,
    })
}

/// The first line of `text` that is not exactly the bot's encoding of its
/// entry. Every line is canonical, so changing `yanked` by re-encoding an
/// entry changes nothing else.
fn non_canonical_line(text: &str, listing: &index::Listing) -> Option<usize> {
    let lines: Vec<&str> = text.lines().collect();
    listing
        .entries
        .iter()
        .zip(&listing.lines)
        .find(|(entry, number)| {
            serde_json::to_string(entry).ok().as_deref() != lines.get(**number).copied()
        })
        .map(|(_, number)| *number)
}

/// Yanks every version of `package` that `blocked` lists.
fn apply_blocks(
    listing: &mut index::Listing,
    blocked: &Blocked,
    package: &str,
    messages: &mut Vec<String>,
) -> Vec<usize> {
    let mut flipped = Vec::new();
    for (i, entry) in listing.entries.iter_mut().enumerate() {
        if !entry.yanked
            && entry
                .version()
                .is_ok_and(|version| blocked.blocks(package, &version))
        {
            entry.yanked = true;
            flipped.push(i);
            messages.push(format!(
                "yanked {}: the index maintainers blocked it",
                entry.version
            ));
        }
    }
    flipped
}

/// Ends a sync for `reason`, still writing any maintainer yanks.
fn stop(
    loaded: &Loaded,
    flipped: &[usize],
    mut messages: Vec<String>,
    reason: String,
) -> Result<Report, Transient> {
    if flipped.is_empty() {
        return Ok(Report::rejected(reason));
    }
    messages.push(reason);
    write_listing(loaded, flipped, &[], messages)
}

/// Writes `loaded` with the `flipped` entries re-encoded and `appended`
/// added, if the result reads back under the client's rules.
fn write_listing(
    loaded: &Loaded,
    flipped: &[usize],
    appended: &[index::Entry],
    messages: Vec<String>,
) -> Result<Report, Transient> {
    let relative = &loaded.relative;
    let mut lines: Vec<String> = loaded
        .existing_text
        .as_deref()
        .unwrap_or("")
        .lines()
        .map(str::to_string)
        .collect();
    let encode = |entry: &index::Entry| {
        serde_json::to_string(entry).map_err(|e| Transient(format!("cannot encode a line: {e}")))
    };
    for &i in flipped {
        lines[loaded.listing.lines[i]] = encode(&loaded.listing.entries[i])?;
    }
    for entry in appended {
        lines.push(encode(entry)?);
    }
    let mut text = lines.join("\n");
    text.push('\n');
    if let Err(e) = index::parse_listing(relative, &text) {
        return Ok(Report::rejected(format!(
            "the updated index file would be invalid ({e}); nothing was written"
        )));
    }
    if let Some(parent) = loaded.file.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| Transient(format!("cannot create {}: {e}", parent.display())))?;
    }
    std::fs::write(&loaded.file, text)
        .map_err(|e| Transient(format!("cannot write {relative}: {e}")))?;
    Ok(Report {
        outcome: Outcome::Changed,
        messages,
    })
}

/// Applies only the maintainers' blocks to `package`, for when its
/// repository is gone or private and cannot be synced.
pub fn block_package(index_dir: &Path, package: &str) -> Result<Report, Transient> {
    if let Err(e) = check_name(package) {
        return Ok(Report::rejected(e));
    }
    let mut loaded = match load(index_dir, package) {
        Ok(loaded) => loaded,
        Err(report) => return Ok(report),
    };
    let blocked = match read_blocked(index_dir) {
        Ok(blocked) => blocked,
        Err(e) => {
            return Ok(Report::rejected(format!(
                "{e}; a maintainer must repair {BLOCKED_FILE}"
            )));
        }
    };
    let mut messages = Vec::new();
    let flipped = apply_blocks(&mut loaded.listing, &blocked, package, &mut messages);
    if flipped.is_empty() {
        return Ok(Report {
            outcome: Outcome::NoOp,
            messages: vec!["no maintainer blocks to apply".to_string()],
        });
    }
    write_listing(&loaded, &flipped, &[], messages)
}

/// Reads the package file at `relative` (a checked package name plus
/// `.json`) under `index_dir`, or `None` if there is none. Every component
/// must be a real directory or regular file, never a symlink, so the read
/// stays inside the index.
fn read_package_file(index_dir: &Path, relative: &str) -> Result<Option<String>, String> {
    let mut path = index_dir.to_path_buf();
    let components: Vec<&str> = relative.split('/').collect();
    for (i, component) in components.iter().enumerate() {
        path.push(component);
        let last = i + 1 == components.len();
        match std::fs::symlink_metadata(&path) {
            Ok(meta) if last && meta.file_type().is_file() => {}
            Ok(meta) if !last && meta.file_type().is_dir() => {}
            Ok(_) => return Err(format!("{relative} is not a regular package file")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("cannot read {relative}: {e}")),
        }
    }
    std::fs::read_to_string(&path)
        .map(Some)
        .map_err(|e| format!("cannot read {relative}: {e}"))
}

/// Checks a release's file count and size from object headers, before
/// hashing reads every file.
fn check_size(store: &Repository, commit: Oid, limits: Limits) -> Result<(), String> {
    let budget = tree::Budget {
        entries: limits.files,
        path_bytes: limits.files.saturating_mul(256),
    };
    let entries = tree::entries_within(store, commit, budget).map_err(|e| {
        if e.contains("too many files") {
            format!("it has more than {} files and directories", limits.files)
        } else {
            e
        }
    })?;
    let odb = store
        .odb()
        .map_err(|e| format!("cannot read its objects: {e}"))?;
    let mut total: u64 = 0;
    for entry in &entries {
        let (size, _) = odb
            .read_header(entry.blob)
            .map_err(|e| format!("cannot read '{}': {e}", entry.path))?;
        total = total.saturating_add(size as u64);
        if total > limits.file_bytes {
            return Err(format!(
                "its files are larger than {} MiB",
                limits.file_bytes >> 20
            ));
        }
    }
    Ok(())
}

/// New releases must say which Taro they are written for. `example` is a
/// version to suggest; the bot suggests none, since its own pinned version
/// says nothing about what the publisher uses.
pub fn missing_taro(example: Option<&semver::Version>) -> String {
    let mut message = format!(
        "its {} has no `taro` field; add the Taro version the package is written for",
        compiler::constants::MANIFEST_FILE
    );
    if let Some(example) = example {
        message.push_str(&format!(", such as `taro = \"{example}\"`"));
    }
    message
}

/// A dependency must be an indexed package with a published, non-yanked
/// version that satisfies it, so clients can resolve the release.
fn check_dependency(
    index_dir: &Path,
    dep: &index::Dependency,
    taro: &semver::Version,
) -> Result<(), String> {
    // The name becomes a path below, so it must be a package name first.
    check_name(&dep.name).map_err(|e| format!("its dependency {e}"))?;
    let relative = index_path(&dep.name);
    let Some(text) = read_package_file(index_dir, &relative)? else {
        return Err(format!(
            "its dependency '{}' is not in the index; publish it first",
            dep.name
        ));
    };
    let listing = index::parse_listing(&relative, &text)?;
    dependency_published(&listing, dep, taro)
}

/// Whether `listing` has a published, non-yanked version satisfying `dep`
/// that is written for `taro` or an older Taro, which the sync bot requires
/// of every dependency of a release written for `taro`. This checks direct
/// dependencies only; it does not guarantee the whole graph resolves.
pub fn dependency_published(
    listing: &index::Listing,
    dep: &index::Dependency,
    taro: &semver::Version,
) -> Result<(), String> {
    let req = semver::VersionReq::parse(&dep.req).map_err(|e| {
        format!(
            "its requirement '{}' on '{}' is invalid: {e}",
            dep.req, dep.name
        )
    })?;
    let matching: Vec<_> = listing
        .entries
        .iter()
        .filter(|entry| !entry.yanked && entry.version().is_ok_and(|version| req.matches(&version)))
        .collect();
    if matching.is_empty() {
        return Err(format!(
            "no published version of its dependency '{}' satisfies {}",
            dep.name, dep.req
        ));
    }
    let written_for = |entry: &index::Entry| {
        entry
            .taro()
            .ok()
            .map(|declared| compiler::package::toolchain::declared(declared.as_ref()).clone())
    };
    if matching
        .iter()
        .any(|entry| written_for(entry).is_some_and(|declared| declared <= *taro))
    {
        Ok(())
    } else {
        Err(format!(
            "every published version of its dependency '{}' that satisfies {} is written for a Taro newer than {taro}",
            dep.name, dep.req
        ))
    }
}

/// Checks the index repository at `dir`, as committed at `HEAD`: every file
/// under `github.com/` is a package file (mode `100644`) that clients can
/// read, each package keeps one `repo_id`, and, compared with `base`, lines
/// are only appended or have `yanked` changed and no package file is
/// removed. Returns the problems found.
///
/// With [`Policy::Unchanged`], package files must also be identical to
/// `base`: package data comes from the sync bot, so a pull request that
/// changes it is a deliberate maintainer repair, not routine.
pub fn check_index(
    dir: &Path,
    base: Option<&str>,
    policy: Policy,
) -> Result<Vec<String>, String> {
    check_index_at(dir, "HEAD", base, policy)
}

/// [`check_index`] of the commit `head` instead of `HEAD`. Only Git objects
/// are read, so a pull request's commit can be checked without checking out
/// its files.
pub fn check_index_at(
    dir: &Path,
    head: &str,
    base: Option<&str>,
    policy: Policy,
) -> Result<Vec<String>, String> {
    let repo =
        Repository::open(dir).map_err(|e| format!("cannot open '{}': {e}", dir.display()))?;
    let head = repo
        .revparse_single(head)
        .and_then(|object| object.peel_to_tree())
        .map_err(|e| format!("cannot read {head}: {e}"))?;
    let mut problems = Vec::new();
    if let Some(entry) = head.get_name(BLOCKED_FILE) {
        let text = repo
            .find_blob(entry.id())
            .ok()
            .filter(|_| entry.filemode() == 0o100644)
            .and_then(|blob| String::from_utf8(blob.content().to_vec()).ok());
        match text {
            Some(text) => {
                if let Err(e) = parse_blocked(&text) {
                    problems.push(e);
                }
            }
            None => problems.push(format!("{BLOCKED_FILE} must be a UTF-8 file with mode 100644")),
        }
    }
    if policy == Policy::Unchanged {
        // Compared by tree ID, so a pull request's package data is never
        // expanded or read.
        let base = base
            .ok_or_else(|| "checking that package files are unchanged needs a base".to_string())?;
        let base_tree = repo
            .revparse_single(base)
            .and_then(|object| object.peel_to_tree())
            .map_err(|e| format!("cannot read the base {base}: {e}"))?;
        let id = |tree: &git2::Tree| tree.get_name("github.com").map(|e| (e.id(), e.filemode()));
        if id(&head) != id(&base_tree) {
            problems.push(
                "package files under github.com/ changed; they are written by the sync bot, and a maintainer repair must be merged deliberately".to_string(),
            );
        }
        return Ok(problems);
    }
    let files = package_files(&repo, &head)?;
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
                if let Some(number) = non_canonical_line(text, &listing) {
                    problems.push(format!(
                        "{path}: line {} is not written the way the sync bot writes lines (compact JSON, fields in order)",
                        number + 1
                    ));
                }
                for entry in &listing.entries {
                    for dep in &entry.deps {
                        if let Err(e) = check_name(&dep.name) {
                            problems.push(format!(
                                "{path}: version {} depends on {e}",
                                entry.version
                            ));
                        }
                    }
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
        let base_files = package_files(&repo, &base_tree)?;
        for (path, old) in base_files {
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

/// What [`check_index`] allows package files to do relative to the base.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Append lines and change `yanked`, as the sync bot does.
    AppendOnly,
    /// Nothing: no package file is added or changed.
    Unchanged,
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
    use super::{
        GitHubRepo, Limits, Outcome, Policy, Report, block_package, check_index, check_name,
        Tags, sync_package,
    };
    use crate::{index, test_support::TempDir};
    use git2::{Oid, Repository, Signature};
    use std::path::{Path, PathBuf};

    const PACKAGE: &str = "github.com/example/dep";

    fn manifest(package: &str, version: &str, require: &str) -> String {
        format!(
            "[package]\nname = \"{package}\"\nversion = \"{version}\"\ntaro = \"0.1.0\"\nkind = \"library\"\n{require}"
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

    /// The listing GitHub would give for the local repository at `path`
    /// (the bot takes it by repository ID).
    fn remote_tags(path: &str) -> Tags {
        let repo = Repository::open(path).unwrap();
        let tags = repo.references_glob("refs/tags/*").unwrap();
        tags.map(|reference| {
            let reference = reference.unwrap();
            let tag = reference.name().unwrap().strip_prefix("refs/tags/").unwrap();
            let commit = reference.peel_to_commit().ok().map(|commit| commit.id());
            (tag.to_string(), commit)
        })
        .collect()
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
            self.sync_with(Limits::default())
        }

        fn sync_with(&self, limits: Limits) -> Report {
            sync_package(
                &self.index,
                PACKAGE,
                &self.repo,
                self.upstream.to_str().unwrap(),
                &remote_tags(self.upstream.to_str().unwrap()),
                limits,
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
        other_line_for(version, yanked, None)
    }

    /// [`other_line`] written for the Taro version `taro`.
    fn other_line_for(version: &str, yanked: bool, taro: Option<&str>) -> String {
        serde_json::to_string(&index::Entry {
            schema: index::schema(),
            version: version.into(),
            tag: format!("v{version}"),
            commit: "1".repeat(40),
            tree_hash: format!("tree1:{}", "2".repeat(64)),
            deps: Vec::new(),
            taro: taro.map(Into::into),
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
    fn first_syncs_append_releases_newest_first_with_the_repo_id() {
        let fixture = fixture("bot-first");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        let listing = fixture.listing();
        let versions: Vec<_> = listing.entries.iter().map(|e| e.version.as_str()).collect();
        assert_eq!(versions, ["1.1.0", "1.0.0"]);
        assert!(listing.entries.iter().all(|e| e.repo_id == Some(7)));
        let expected = index::describe(&fixture.upstream(), PACKAGE, "v1.0.0").unwrap();
        assert_eq!(listing.entries[1].tree_hash, expected.tree_hash);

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
    fn releases_declare_their_taro_version() {
        let fixture = fixture("bot-taro");
        fixture.release(
            "v1.0.0",
            &manifest(PACKAGE, "1.0.0", "").replace("taro = \"0.1.0\"\n", ""),
        );
        let missing = fixture.sync();
        assert_eq!(missing.outcome, Outcome::Rejected);
        assert!(mentions(&missing, "has no `taro` field"), "{missing:?}");

        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        let added = fixture.sync();
        assert_eq!(added.outcome, Outcome::Changed, "{added:?}");
        let listing = fixture.listing();
        let entry = listing.entries.iter().find(|e| e.version == "1.1.0").unwrap();
        assert_eq!(entry.taro.as_deref(), Some("0.1.0"));
    }

    #[test]
    fn dependencies_must_build_on_the_release_taro_version() {
        let fixture = fixture("bot-dep-taro");
        let require = "\n[require]\n\"github.com/example/io\" = \"^1\"\n";
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", require));
        let io = fixture.index.join("github.com/example/io.json");
        std::fs::create_dir_all(io.parent().unwrap()).unwrap();
        std::fs::write(&io, other_line_for("1.0.0", false, Some("0.2.0")) + "\n").unwrap();
        let newer = fixture.sync();
        assert_eq!(newer.outcome, Outcome::Rejected);
        assert!(mentions(&newer, "written for a Taro newer than 0.1.0"), "{newer:?}");

        // A line without `taro` is written for 0.1.0.
        std::fs::write(
            &io,
            other_line_for("1.0.0", false, Some("0.2.0")) + "\n" + &other_line("1.1.0", false) + "\n",
        )
        .unwrap();
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
    }

    #[test]
    fn releases_with_unusable_aliases_are_refused() {
        let fixture = fixture("bot-alias");
        let io = fixture.index.join("github.com/example/io.json");
        std::fs::create_dir_all(io.parent().unwrap()).unwrap();
        std::fs::write(&io, other_line("1.0.0", false) + "\n").unwrap();
        let require = "\n[require]\n\"github.com/example/io\" = { version = \"^1\", alias = \"match\" }\n";
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", require));
        let refused = fixture.sync();
        assert_eq!(refused.outcome, Outcome::Rejected);
        assert!(mentions(&refused, "`match` is not a valid alias"), "{refused:?}");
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
            [("1.1.0".to_string(), false), ("1.0.0".to_string(), true)]
        );
        let after = std::fs::read_to_string(fixture.file()).unwrap();
        assert_eq!(
            after.lines().next().unwrap(),
            before[0],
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
        assert_eq!(check_index(&dir, None, Policy::AppendOnly).unwrap(), Vec::<String>::new());

        let yanked = other_line("1.0.0", true);
        std::fs::write(
            dir.join("github.com/example/io.json"),
            format!("{yanked}\n{}\n", other_line("1.1.0", false)),
        )
        .unwrap();
        commit_all(&repo, "yank and append");
        let base = base.to_string();
        assert_eq!(
            check_index(&dir, Some(&base), Policy::AppendOnly).unwrap(),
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

        let problems = check_index(&dir, Some(&base), Policy::AppendOnly).unwrap().join("\n");
        assert!(problems.contains("io.json: line 1 changed"), "{problems}");
        assert!(problems.contains("fs.json was removed"), "{problems}");
        assert!(
            problems.contains("Upper.json is not a package file"),
            "{problems}"
        );
        assert!(problems.contains("exec.json has mode 100755"), "{problems}");
    }

    #[test]
    fn invalid_old_tags_never_hide_new_releases() {
        // Tags from before the repository used Taro never validate. They
        // are older than real releases, so newest-first examination reaches
        // the release however many there are.
        let fixture = fixture("bot-starve");
        for minor in 0..5 {
            fixture.release(&format!("v0.{minor}.0"), "not a manifest = \n");
        }
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let limits = Limits {
            examined: 3,
            ..Limits::default()
        };
        let report = fixture.sync_with(limits);
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), false)]);
        assert!(mentions(&report, "3 older tags were not examined"), "{report:?}");
    }

    #[test]
    fn oversized_releases_are_refused_before_hashing() {
        let fixture = fixture("bot-size");
        std::fs::write(fixture.upstream.join("big.bin"), vec![0u8; 4096]).unwrap();
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let bytes = fixture.sync_with(Limits {
            file_bytes: 1024,
            ..Limits::default()
        });
        assert_eq!(bytes.outcome, Outcome::Rejected, "{bytes:?}");
        assert!(mentions(&bytes, "larger than"), "{bytes:?}");
        let files = fixture.sync_with(Limits {
            files: 1,
            ..Limits::default()
        });
        assert!(mentions(&files, "more than 1 files"), "{files:?}");
    }

    #[test]
    fn only_the_exact_yank_tag_yanks() {
        let fixture = fixture("bot-yank-exact");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        fixture.tag("yank/1.0.0", commit);
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::NoOp, "{report:?}");
        assert!(mentions(&report, "`yank/1.0.0` names no indexed tag"), "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), false)]);
    }

    #[test]
    fn dependency_names_never_leave_the_index() {
        let fixture = fixture("bot-dep-path");
        // A file the bot must never read as a dependency's listing.
        std::fs::write(
            fixture.index.join("outside.json"),
            other_line("1.0.0", false) + "\n",
        )
        .unwrap();
        let require = "\n[require]\n\"github.com/../outside\" = \"^1\"\n";
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", require));
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected, "{report:?}");
        assert!(!fixture.file().exists());
    }

    #[test]
    fn package_files_are_never_read_through_symlinks() {
        let fixture = fixture("bot-symlink");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let outside = fixture.index.parent().unwrap().join("outside.json");
        std::fs::write(&outside, other_line("1.0.0", false) + "\n").unwrap();
        std::fs::create_dir_all(fixture.file().parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(&outside, fixture.file()).unwrap();
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected, "{report:?}");
        assert!(mentions(&report, "is not a regular package file"), "{report:?}");
    }

    #[test]
    fn pull_requests_may_not_change_package_files() {
        let dir = TempDir::new("check-unchanged");
        let (repo, base) = index_repo(
            &dir,
            &[("github.com/example/io.json", format!("{}\n", other_line("1.0.0", false)))],
        );
        let base = base.to_string();
        std::fs::write(dir.join("README.md"), "docs only").unwrap();
        commit_all(&repo, "docs");
        assert_eq!(
            check_index(&dir, Some(&base), Policy::Unchanged).unwrap(),
            Vec::<String>::new()
        );

        // An unyank and a new package both pass the bot's append-only rule,
        // but a pull request cannot make them.
        std::fs::write(
            dir.join("github.com/example/io.json"),
            format!("{}\n", other_line("1.0.0", true)),
        )
        .unwrap();
        std::fs::write(
            dir.join("github.com/example/fs.json"),
            format!("{}\n", other_line("1.0.0", false)),
        )
        .unwrap();
        commit_all(&repo, "data");
        assert!(
            check_index(&dir, Some(&base), Policy::AppendOnly)
                .unwrap()
                .is_empty()
        );
        let problems = check_index(&dir, Some(&base), Policy::Unchanged)
            .unwrap()
            .join("\n");
        assert!(problems.contains("package files under github.com/ changed"), "{problems}");
        assert!(check_index(&dir, None, Policy::Unchanged).is_err());
    }

    #[test]
    fn index_checks_reject_malformed_dependency_names() {
        let dir = TempDir::new("check-dep-name");
        let mut entry: index::Entry =
            serde_json::from_str(&other_line("1.0.0", false)).unwrap();
        entry.deps.push(index::Dependency {
            name: "github.com/../outside".into(),
            req: "^1".into(),
            alias: "outside".into(),
        });
        let line = serde_json::to_string(&entry).unwrap();
        index_repo(&dir, &[("github.com/example/io.json", format!("{line}\n"))]);
        let problems = check_index(&dir, None, Policy::AppendOnly)
            .unwrap()
            .join("\n");
        assert!(problems.contains("depends on"), "{problems}");
    }

    #[test]
    fn maintainers_can_block_packages_and_versions() {
        let fixture = fixture("bot-blocked");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        let blocked = fixture.index.join("blocked.txt");

        // A blocked version is yanked, stays yanked without a yank tag, and
        // an unindexed one is never added.
        std::fs::write(&blocked, format!("# takedowns\n{PACKAGE} 1.0.0\n{PACKAGE} 1.1.0\n")).unwrap();
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        assert!(mentions(&report, "blocked version 1.1.0"), "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), true)]);
        // The blocked v1.1.0 tag is still there, so the request is refused.
        assert_eq!(fixture.sync().outcome, Outcome::Rejected);
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), true)]);

        std::fs::write(&blocked, format!("{PACKAGE}\n")).unwrap();
        let frozen = fixture.sync();
        assert_eq!(frozen.outcome, Outcome::Rejected);
        assert!(mentions(&frozen, "blocked by the index maintainers"), "{frozen:?}");
    }

    #[test]
    fn lines_must_be_canonical_so_yanks_change_only_the_flag() {
        let fixture = fixture("bot-canonical");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        let text = std::fs::read_to_string(fixture.file()).unwrap();
        // Valid JSON, but not the bot's encoding: a yank would rewrite more
        // than the flag, so the bot refuses until a maintainer repairs it.
        let spaced = text.replace("\"yanked\":false", "\"yanked\": false");
        std::fs::write(fixture.file(), &spaced).unwrap();
        fixture.tag("yank/v1.0.0", commit);
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected, "{report:?}");
        assert!(mentions(&report, "not written the way the sync bot writes"), "{report:?}");

        let dir = TempDir::new("check-canonical");
        index_repo(&dir, &[("github.com/example/dep.json", spaced)]);
        let problems = check_index(&dir, None, Policy::AppendOnly)
            .unwrap()
            .join("\n");
        assert!(problems.contains("line 1 is not written the way"), "{problems}");
    }

    #[test]
    fn index_checks_validate_the_block_list() {
        let dir = TempDir::new("check-blocked");
        index_repo(&dir, &[("blocked.txt", "github.com/acme/x 1.0.0\nGitHub.com/Acme/y\n".into())]);
        let problems = check_index(&dir, None, Policy::AppendOnly)
            .unwrap()
            .join("\n");
        assert!(problems.contains("blocked.txt:2"), "{problems}");
        assert!(!problems.contains("blocked.txt:1"), "{problems}");
    }

    #[test]
    fn yanks_and_blocks_survive_a_failed_fetch() {
        let fixture = fixture("bot-flip-then-fail");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        // The repository is unreachable, so fetching the new v2.0.0 fails.
        std::fs::remove_dir_all(&fixture.upstream).unwrap();
        let sync = |tags: &[&str]| {
            let tags: Tags = tags.iter().map(|tag| (tag.to_string(), Some(commit))).collect();
            sync_package(
                &fixture.index,
                PACKAGE,
                &fixture.repo,
                fixture.upstream.to_str().unwrap(),
                &tags,
                Limits::default(),
            )
        };

        // A maintainer block is written before the failed download.
        std::fs::write(fixture.index.join("blocked.txt"), format!("{PACKAGE} 1.0.0\n")).unwrap();
        let report = sync(&["v1.0.0", "v2.0.0"]).unwrap();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        assert!(mentions(&report, "blocked"), "{report:?}");
        assert!(mentions(&report, "request another sync for `v2.0.0`"), "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), true)]);

        // Lifting it unyanks, since the listing is complete.
        std::fs::write(fixture.index.join("blocked.txt"), "").unwrap();
        sync(&["v1.0.0", "v2.0.0"]).unwrap();
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), false)]);

        // So is an author's yank.
        let report = sync(&["v1.0.0", "v2.0.0", "yank/v1.0.0"]).unwrap();
        assert!(mentions(&report, "yanked 1.0.0"), "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), true)]);

        // With nothing to write, the failure is transient.
        assert!(sync(&["v1.0.0", "v2.0.0", "yank/v1.0.0"]).is_err());
    }

    #[test]
    fn tags_on_other_objects_still_count_as_yanks_but_never_as_releases() {
        let fixture = fixture("bot-unpeeled");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        fixture.release("1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        let tags: Tags = [
            ("v1.0.0".to_string(), Some(commit)),
            ("yank/v1.0.0".to_string(), None),
            ("v2.0.0".to_string(), None),
            ("2.0.0".to_string(), Some(commit)),
        ]
        .into_iter()
        .collect();
        let report = sync_package(
            &fixture.index,
            PACKAGE,
            &fixture.repo,
            fixture.upstream.to_str().unwrap(),
            &tags,
            Limits::default(),
        )
        .unwrap();
        assert!(mentions(&report, "`2.0.0` does not point at a commit")
            || mentions(&report, "`v2.0.0` does not point at a commit"), "{report:?}");
        // v1.1.0 is absent from the listing, so its tag is gone: unchanged.
        let mut versions = fixture.versions();
        versions.sort();
        assert_eq!(versions, [("1.0.0".to_string(), true), ("1.1.0".to_string(), false)]);
    }

    #[test]
    fn blocks_alone_apply_to_private_or_deleted_repositories() {
        let fixture = fixture("bot-block-only");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        assert_eq!(block_package(&fixture.index, PACKAGE).unwrap().outcome, Outcome::NoOp);
        std::fs::write(fixture.index.join("blocked.txt"), format!("{PACKAGE} 1.0.0\n")).unwrap();
        let report = block_package(&fixture.index, PACKAGE).unwrap();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), true)]);
    }

    #[test]
    fn a_malformed_block_list_is_a_maintainer_fault() {
        let fixture = fixture("bot-block-bad");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        std::fs::write(fixture.index.join("blocked.txt"), "Not A Name\n").unwrap();
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Rejected, "{report:?}");
        assert!(mentions(&report, "a maintainer must repair blocked.txt"), "{report:?}");
    }

    #[test]
    fn syncs_stop_in_time_and_keep_validated_releases() {
        let fixture = fixture("bot-deadline");
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        fixture.release("v2.0.0", &manifest(PACKAGE, "2.0.0", ""));
        let none = fixture.sync_with(Limits {
            time: std::time::Duration::ZERO,
            ..Limits::default()
        });
        assert!(mentions(&none, "2 older tags were not examined"), "{none:?}");

        let one = fixture.sync_with(Limits {
            added: 1,
            ..Limits::default()
        });
        assert_eq!(one.outcome, Outcome::Changed, "{one:?}");
        assert!(mentions(&one, "1 older tags are left for the next sync"), "{one:?}");
        assert_eq!(fixture.versions(), [("2.0.0".to_string(), false)]);
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        assert_eq!(fixture.versions().len(), 2);
    }

    /// Serves `dir` over the smart `git://` protocol, where libgit2 counts
    /// downloaded bytes (its local transport copies objects without a pack).
    struct GitDaemon {
        child: std::process::Child,
        pid_file: PathBuf,
        port: u16,
    }

    impl GitDaemon {
        /// None when `git daemon` is not installed (some Linux
        /// distributions package it separately).
        fn serve(dir: &Path) -> Option<GitDaemon> {
            let port = std::net::TcpListener::bind("127.0.0.1:0")
                .unwrap()
                .local_addr()
                .unwrap()
                .port();
            // `git` may be a shim that runs the daemon as a child, so the
            // daemon is stopped by its pid file, and it gets no handle on
            // the test's output to keep open.
            let pid_file = dir.join("git-daemon.pid");
            let child = std::process::Command::new("git")
                .arg("daemon")
                .arg(format!("--base-path={}", dir.display()))
                .arg(format!("--pid-file={}", pid_file.display()))
                .args(["--export-all", "--reuseaddr", "--listen=127.0.0.1"])
                .arg(format!("--port={port}"))
                .arg(dir)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .expect("git");
            let mut daemon = GitDaemon {
                child,
                pid_file,
                port,
            };
            for _ in 0..100 {
                if std::net::TcpStream::connect(("127.0.0.1", port)).is_ok() {
                    return Some(daemon);
                }
                if daemon.child.try_wait().unwrap().is_some() && !daemon.pid_file.exists() {
                    return None;
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            panic!("git daemon did not start");
        }
    }

    impl Drop for GitDaemon {
        fn drop(&mut self) {
            if let Ok(pid) = std::fs::read_to_string(&self.pid_file) {
                let _ = std::process::Command::new("kill")
                    .arg(pid.trim())
                    .status();
            }
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }

    #[test]
    fn downloads_are_capped() {
        let fixture = fixture("bot-fetch-cap");
        // Incompressible content, so the pack is at least this large.
        let mut state = 0x2545_f491_u32;
        let noise: Vec<u8> = (0..200_000)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state as u8
            })
            .collect();
        std::fs::write(fixture.upstream.join("noise.bin"), noise).unwrap();
        fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let Some(daemon) = GitDaemon::serve(fixture.upstream.parent().unwrap()) else {
            eprintln!("skipped: `git daemon` is not installed");
            return;
        };
        let url = format!("git://127.0.0.1:{}/upstream", daemon.port);
        let sync = |fetch_bytes| {
            sync_package(
                &fixture.index,
                PACKAGE,
                &fixture.repo,
                &url,
                &remote_tags(fixture.upstream.to_str().unwrap()),
                Limits {
                    fetch_bytes,
                    ..Limits::default()
                },
            )
            .unwrap()
        };
        let capped = sync(50_000);
        assert_eq!(capped.outcome, Outcome::Rejected, "{capped:?}");
        assert!(mentions(&capped, "to download"), "{capped:?}");
        let allowed = sync(1 << 20);
        assert_eq!(allowed.outcome, Outcome::Changed, "{allowed:?}");
    }

    #[test]
    fn listed_tags_alone_decide_releases_and_yanks() {
        // The name resolves to a repository whose tags differ from the
        // listing GitHub gave for the pinned ID.
        let fixture = fixture("bot-listed");
        let listed_commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let sync = |listed: &[(&str, Oid)]| {
            let listed: Tags = listed
                .iter()
                .map(|(tag, commit)| (tag.to_string(), Some(*commit)))
                .collect();
            sync_package(
                &fixture.index,
                PACKAGE,
                &fixture.repo,
                fixture.upstream.to_str().unwrap(),
                &listed,
                Limits::default(),
            )
            .unwrap()
        };
        assert_eq!(sync(&[("v1.0.0", listed_commit)]).outcome, Outcome::Changed);

        // A yank tag only the URL's repository has is ignored.
        fixture.tag("yank/v1.0.0", listed_commit);
        let ignored = sync(&[("v1.0.0", listed_commit)]);
        assert_eq!(ignored.outcome, Outcome::NoOp, "{ignored:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), false)]);

        // A release the URL serves with different content is refused.
        fixture.release("v1.1.0", &manifest(PACKAGE, "1.1.0", ""));
        let refused = sync(&[("v1.0.0", listed_commit), ("v1.1.0", listed_commit)]);
        assert!(mentions(&refused, "the tag moved"), "{refused:?}");
        assert_eq!(fixture.versions().len(), 1);
    }

    #[test]
    fn a_failed_fetch_keeps_releases_already_validated() {
        let fixture = fixture("bot-fetch-fails");
        let first = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let second = fixture.release("v2.0.0", &manifest(PACKAGE, "2.0.0", ""));
        // Tags are examined newest first: v2.0.0 validates, then v1.5.0,
        // which the URL does not serve, fails to fetch.
        let listed: Tags = [
            ("v2.0.0".to_string(), Some(second)),
            ("v1.5.0".to_string(), Some(first)),
            ("v1.0.0".to_string(), Some(first)),
        ]
        .into_iter()
        .collect();
        let report = sync_package(
            &fixture.index,
            PACKAGE,
            &fixture.repo,
            fixture.upstream.to_str().unwrap(),
            &listed,
            Limits::default(),
        )
        .unwrap();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        assert!(mentions(&report, "request another sync for `v1.5.0`"), "{report:?}");
        assert_eq!(fixture.versions(), [("2.0.0".to_string(), false)]);
    }

    #[test]
    fn tags_on_trees_are_refused_not_retried() {
        let fixture = fixture("bot-tree-tag");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        let tree = fixture.upstream().find_commit(commit).unwrap().tree_id();
        fixture.tag("v2.0.0", tree);
        let report = fixture.sync();
        assert_eq!(report.outcome, Outcome::Changed, "{report:?}");
        assert!(mentions(&report, "does not point at a commit"), "{report:?}");
        assert_eq!(fixture.versions(), [("1.0.0".to_string(), false)]);
    }

    #[test]
    fn unusable_new_versions_are_refusals_not_noops() {
        let fixture = fixture("bot-unusable-new");
        let commit = fixture.release("v1.0.0", &manifest(PACKAGE, "1.0.0", ""));
        assert_eq!(fixture.sync().outcome, Outcome::Changed);
        let sync = |tags: &[(&str, Option<Oid>)]| {
            let tags: Tags = tags.iter().map(|(tag, commit)| (tag.to_string(), *commit)).collect();
            sync_package(
                &fixture.index,
                PACKAGE,
                &fixture.repo,
                fixture.upstream.to_str().unwrap(),
                &tags,
                Limits::default(),
            )
            .unwrap()
        };
        let tree = sync(&[("v1.0.0", Some(commit)), ("v2.0.0", None)]);
        assert_eq!(tree.outcome, Outcome::Rejected, "{tree:?}");
        let other = fixture.release("2.0.0", &manifest(PACKAGE, "2.0.0", ""));
        let split = sync(&[("v1.0.0", Some(commit)), ("v2.0.0", Some(commit)), ("2.0.0", Some(other))]);
        assert_eq!(split.outcome, Outcome::Rejected, "{split:?}");
        let build = sync(&[("v1.0.0", Some(commit)), ("v2.0.0+build", Some(other))]);
        assert_eq!(build.outcome, Outcome::Rejected, "{build:?}");
        std::fs::write(fixture.index.join("blocked.txt"), format!("{PACKAGE} 2.0.0\n")).unwrap();
        let blocked = sync(&[("v1.0.0", Some(commit)), ("v2.0.0", Some(other))]);
        assert_eq!(blocked.outcome, Outcome::Rejected, "{blocked:?}");
        // The same problems on an indexed version change nothing.
        let indexed = sync(&[("v1.0.0", Some(commit)), ("1.0.0", None), ("v1.0.0+b", Some(other))]);
        assert_eq!(indexed.outcome, Outcome::NoOp, "{indexed:?}");
    }
}
