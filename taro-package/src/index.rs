//! The package index: a Git repository holding one file of JSON lines per
//! package, each line a released version. The client keeps a bare clone in
//! the package cache and only ever fast-forwards it. See
//! `docs/design/package-index.md` sections 3 and 7.

use crate::{git, tree};
use compiler::{
    compile::source::DiskSources,
    constants::MANIFEST_FILE,
    package::{
        manifest::{Manifest, ManifestDependency},
        toolchain,
        utils::{cache_home, get_package_name, normalize_module_path},
    },
};
use git2::{ErrorCode, ObjectType, Oid, Repository};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

/// Where the public index lives unless `TARO_INDEX` names another URL.
pub const DEFAULT_URL: &str = "https://github.com/Mantton/taro-index.git";
pub const URL_VARIABLE: &str = "TARO_INDEX";
const SCHEMA: u32 = 1;
const BRANCH: &str = "refs/heads/main";
/// Where a refresh fetches to before the result is checked and accepted.
const FETCHED: &str = "refs/taro/fetched";

pub fn url() -> String {
    std::env::var(URL_VARIABLE)
        .ok()
        .map(|value| value.trim().to_string())
        .filter(|value| !value.is_empty())
        .unwrap_or_else(|| DEFAULT_URL.to_string())
}

/// Whether the index can list `package`. Only public `github.com`
/// repositories are indexed in v1; other hosts always resolve through Git.
pub fn indexable(package: &str) -> bool {
    package.starts_with("github.com/")
}

/// One dependency of an indexed version.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dependency {
    pub name: String,
    pub req: String,
    /// The name the package imports it under.
    pub alias: String,
}

/// One line of a package's index file: a released version.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
    pub schema: u32,
    pub version: String,
    pub tag: String,
    pub commit: String,
    pub tree_hash: String,
    pub deps: Vec<Dependency>,
    /// The Taro version the release was written for, from its manifest.
    /// Lines without it mean `toolchain::UNDECLARED`, so every line written
    /// before the field existed keeps its encoding.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub taro: Option<String>,
    /// The GitHub repository ID, pinned by the sync bot when the package is
    /// first published. `describe` cannot know it; every published line has it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repo_id: Option<u64>,
    pub yanked: bool,
}

impl Entry {
    pub fn version(&self) -> Result<semver::Version, String> {
        semver::Version::parse(&self.version)
            .map_err(|e| format!("has an invalid version '{}': {e}", self.version))
    }

    /// The `taro` version the line records, if any.
    pub fn taro(&self) -> Result<Option<semver::Version>, String> {
        let Some(taro) = &self.taro else {
            return Ok(None);
        };
        let version = semver::Version::parse(taro)
            .map_err(|e| format!("has an invalid taro version '{taro}': {e}"))?;
        toolchain::validate(&version).map_err(|e| format!("has an invalid taro version: {e}"))?;
        Ok(Some(version))
    }

    /// Whether this Taro can build the release.
    pub fn buildable(&self) -> bool {
        self.taro().is_ok_and(|taro| toolchain::buildable(taro.as_ref()))
    }

    pub fn revision(&self) -> Result<Oid, String> {
        if self.commit.len() != 40 {
            return Err(format!("has an invalid commit '{}'", self.commit));
        }
        Oid::from_str(&self.commit)
            .map_err(|e| format!("has an invalid commit '{}': {e}", self.commit))
    }

    /// Checks a line read from the index. The version, its tag and (once
    /// fetched) the manifest must all name the same release, so a line can
    /// never present one release as another.
    pub fn validate(&self) -> Result<semver::Version, String> {
        let version = self.version()?;
        if !version.build.is_empty() {
            return Err(format!("has build metadata in its version '{version}'"));
        }
        if git::parse_tag_version(&self.tag).as_ref() != Some(&version) {
            return Err(format!("says the tag `{}` is version {version}", self.tag));
        }
        self.revision()?;
        self.taro()?;
        let digest = self
            .tree_hash
            .strip_prefix(tree::SCHEME)
            .and_then(|rest| rest.strip_prefix(':'));
        if !digest.is_some_and(|digest| {
            digest.len() == 64
                && digest
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        }) {
            return Err(format!("has an invalid tree hash '{}'", self.tree_hash));
        }
        for dep in &self.deps {
            semver::VersionReq::parse(&dep.req).map_err(|e| {
                format!(
                    "has an invalid requirement '{}' on '{}': {e}",
                    dep.req, dep.name
                )
            })?;
        }
        if self.repo_id.is_none() {
            return Err("has no repo_id".to_string());
        }
        Ok(version)
    }
}

/// The versions the index lists for one package.
#[derive(Debug, Clone)]
pub struct Listing {
    pub entries: Vec<Entry>,
    /// The 0-based line each entry was read from.
    pub lines: Vec<usize>,
    /// Lines in a newer schema than this taro reads. They are skipped, so a
    /// new line format never breaks older clients.
    pub newer_schema: usize,
}

/// The highest schema this taro reads and writes.
pub const fn schema() -> u32 {
    SCHEMA
}

/// Parses an index file with the client's rules. `path` names it in errors.
pub fn parse_listing(path: &str, text: &str) -> Result<Listing, String> {
    let mut listing = Listing {
        entries: Vec::new(),
        lines: Vec::new(),
        newer_schema: 0,
    };
    let mut seen: Vec<semver::Version> = Vec::new();
    for (number, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let location = format!("the package index line {path}:{}", number + 1);
        let value: serde_json::Value =
            serde_json::from_str(line).map_err(|e| format!("{location} is not valid JSON: {e}"))?;
        let schema = value
            .get("schema")
            .and_then(serde_json::Value::as_u64)
            .ok_or_else(|| format!("{location} has no schema"))?;
        if schema > u64::from(SCHEMA) {
            listing.newer_schema += 1;
            continue;
        }
        if schema != u64::from(SCHEMA) {
            return Err(format!("{location} uses unknown schema {schema}"));
        }
        // A missing `taro` means 0.1.0; a present one must be a version.
        if value.get("taro").is_some_and(|taro| !taro.is_string()) {
            return Err(format!("{location} has a `taro` that is not a version string"));
        }
        let entry: Entry =
            serde_json::from_value(value).map_err(|e| format!("{location} is invalid: {e}"))?;
        let version = entry.validate().map_err(|e| format!("{location} {e}"))?;
        if seen
            .iter()
            .any(|other| other.cmp_precedence(&version).is_eq())
        {
            return Err(format!("{location} lists version {version} again"));
        }
        seen.push(version);
        listing.entries.push(entry);
        listing.lines.push(number);
    }
    Ok(listing)
}

/// A local copy of the index, pinned at one state for the whole sync.
pub struct Index {
    repo: Repository,
    head: Oid,
}

fn local_path(url: &str) -> Result<PathBuf, String> {
    let digest = blake3::hash(url.as_bytes()).to_hex();
    Ok(cache_home()?.join("index").join(&digest[..16]))
}

impl Index {
    /// The local copy as last fetched, without touching the network.
    pub fn open_local(url: &str) -> Option<Index> {
        let repo = Repository::open_bare(local_path(url).ok()?).ok()?;
        let head = repo.refname_to_id(BRANCH).ok()?;
        Some(Index { repo, head })
    }

    /// Fetches the index from `url`. The index is append-only, so the
    /// fetched state must descend from the last one accepted; a rewritten
    /// history is refused rather than trusted. A remote that is behind the
    /// local copy (a lagging mirror) leaves the newer local state in place.
    /// The caller holds the package cache lock.
    pub fn refresh(url: &str) -> Result<Index, String> {
        let path = local_path(url)?;
        let repo = match Repository::open_bare(&path) {
            Ok(repo) => repo,
            // Missing, or left half-created by an interrupted first refresh.
            Err(_) => {
                std::fs::create_dir_all(&path)
                    .map_err(|e| format!("cannot create '{}': {e}", path.display()))?;
                Repository::init_bare(&path).map_err(|e| {
                    format!("cannot create the index copy at '{}': {e}", path.display())
                })?
            }
        };

        // A fetch that does not update the destination must not be mistaken
        // for a fresh one, so drop any earlier attempt's result first.
        match repo.find_reference(FETCHED) {
            Ok(mut stale) => stale
                .delete()
                .map_err(|e| format!("cannot reset the index copy: {e}"))?,
            Err(e) if e.code() == ErrorCode::NotFound => {}
            Err(e) => return Err(format!("cannot read the index copy: {e}")),
        }
        git::fetch(&repo, url, &format!("+{BRANCH}:{FETCHED}"), false)
            .map_err(|e| format!("cannot fetch '{}': {}", git::redact(url), e.message()))?;
        let fetched = repo
            .refname_to_id(FETCHED)
            .map_err(|_| format!("'{}' has no main branch", git::redact(url)))?;
        let current = match repo.refname_to_id(BRANCH) {
            Ok(current) => Some(current),
            Err(e) if e.code() == ErrorCode::NotFound => None,
            Err(e) => return Err(format!("cannot read the index copy: {e}")),
        };
        let descends = |child: Oid, ancestor: Oid| {
            repo.graph_descendant_of(child, ancestor)
                .map_err(|e| format!("cannot compare index states: {e}"))
        };
        let head = match current {
            None => fetched,
            Some(current) if current == fetched => current,
            Some(current) if descends(fetched, current)? => fetched,
            Some(current) if descends(current, fetched)? => current,
            Some(current) => {
                return Err(format!(
                    "'{}' rewrote its history (main moved from {current} to {fetched}, which \
                     does not descend from it); refusing to use it. If the index really was \
                     reset, delete '{}' and retry",
                    git::redact(url),
                    path.display()
                ));
            }
        };
        if current != Some(head) {
            repo.reference(BRANCH, head, true, "index refresh")
                .map_err(|e| format!("cannot update the index copy: {e}"))?;
        }
        Ok(Index { repo, head })
    }

    /// Every version of `package` the index lists, or `None` if the index has
    /// no file for it. A file that exists means the package is indexed, even
    /// if it lists nothing this taro can use, so it never falls back to Git.
    pub fn versions(&self, package: &str) -> Result<Option<Listing>, String> {
        let path = format!("{package}.json");
        let Some(text) = self.read_file(&path)? else {
            return Ok(None);
        };
        parse_listing(&path, &text).map(Some)
    }

    /// The contents of the regular file at `path`, or `None` if there is
    /// nothing at `path`. Anything else there is an error, never "absent".
    fn read_file(&self, path: &str) -> Result<Option<String>, String> {
        let unreadable = |e: git2::Error| format!("cannot read {path} in the package index: {e}");
        let mut tree = self
            .repo
            .find_commit(self.head)
            .and_then(|commit| commit.tree())
            .map_err(unreadable)?;
        // One component at a time: libgit2's path lookup also reports
        // "not found" when a parent is a file, which must not read as absent.
        let components: Vec<&str> = path.split('/').collect();
        let (last, parents) = components.split_last().expect("split yields one component");
        for (depth, name) in parents.iter().enumerate() {
            let Some((id, kind)) = tree.get_name(name).map(|entry| (entry.id(), entry.kind()))
            else {
                return Ok(None);
            };
            if kind != Some(ObjectType::Tree) {
                let prefix = components[..=depth].join("/");
                return Err(format!("{prefix} in the package index is not a directory"));
            }
            tree = self.repo.find_tree(id).map_err(unreadable)?;
        }
        let Some((id, kind, mode)) = tree
            .get_name(last)
            .map(|entry| (entry.id(), entry.kind(), entry.filemode()))
        else {
            return Ok(None);
        };
        if kind != Some(ObjectType::Blob) || mode != 0o100644 {
            return Err(format!("{path} in the package index is not a regular file"));
        }
        let blob = self.repo.find_blob(id).map_err(unreadable)?;
        let text = std::str::from_utf8(blob.content())
            .map_err(|_| format!("{path} in the package index is not UTF-8"))?;
        Ok(Some(text.to_string()))
    }
}

/// The release [`select`] chose, and the newest release it skipped because
/// this Taro cannot build it, if that one is newer.
#[derive(Debug)]
pub struct Selected<'l> {
    pub entry: &'l Entry,
    pub skipped: Option<&'l Entry>,
}

impl Selected<'_> {
    /// A note about the newer release that needs another Taro.
    pub fn skipped_note(&self, package: &str) -> Option<String> {
        let skipped = self.skipped?;
        Some(format!(
            "'{package}' {} is written for Taro {}, which this Taro ({}) cannot build; using {}",
            skipped.version,
            skipped.taro.clone().unwrap_or_else(|| toolchain::UNDECLARED.to_string()),
            toolchain::running(),
            self.entry.version
        ))
    }
}

/// The highest non-yanked version this Taro can build that satisfies every
/// requirement, limited to versions published from `at` when other
/// selectors fixed the commit. The range, yank status and commit narrow the
/// candidates before buildability, so a message about the Taro version only
/// ever names a release that would otherwise be chosen.
pub fn select<'l>(
    listing: &'l Listing,
    reqs: &[semver::VersionReq],
    at: Option<Oid>,
) -> Result<Selected<'l>, String> {
    let mut best: Option<(semver::Version, &Entry)> = None;
    let mut best_any: Option<(semver::Version, &Entry)> = None;
    let newer = |version: &semver::Version, current: &Option<(semver::Version, &Entry)>| {
        current
            .as_ref()
            .is_none_or(|(current, _)| version.cmp_precedence(current).is_gt())
    };
    for entry in listing.entries.iter().filter(|entry| !entry.yanked) {
        let version = entry.version()?;
        if !reqs.iter().all(|req| req.matches(&version)) {
            continue;
        }
        if at.is_some_and(|at| entry.revision().ok() != Some(at)) {
            continue;
        }
        if newer(&version, &best_any) {
            best_any = Some((version.clone(), entry));
        }
        if entry.buildable() && newer(&version, &best) {
            best = Some((version, entry));
        }
    }
    if let Some((_, entry)) = best {
        let skipped = best_any
            .map(|(_, newest)| newest)
            .filter(|newest| !std::ptr::eq(*newest, entry));
        return Ok(Selected { entry, skipped });
    }
    if let Some((_, newest)) = best_any {
        return Err(format!(
            "version {} is written for Taro {}, and no matching version builds on this Taro ({})",
            newest.version,
            newest.taro.clone().unwrap_or_else(|| toolchain::UNDECLARED.to_string()),
            toolchain::running()
        ));
    }
    let reqs = reqs
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let mut message = match at {
        Some(at) => format!("no published version at {at} satisfies {reqs}"),
        None => format!("no published version satisfies {reqs}"),
    };
    if listing.newer_schema > 0 {
        message.push_str(&format!(
            " ({} listed versions need a newer taro)",
            listing.newer_schema
        ));
    }
    Err(message)
}

/// The dependencies `manifest` publishes. Only plain version requirements on
/// other packages can be published, since they are resolved from the index.
pub fn manifest_dependencies(manifest: &Manifest) -> Result<Vec<Dependency>, String> {
    let mut deps = Vec::new();
    for (name, dependency) in manifest.require.iter().flatten() {
        let name = normalize_module_path(name)?;
        let (req, alias) = match dependency {
            ManifestDependency::Simple(req) => (req, None),
            ManifestDependency::Detailed {
                version: Some(req),
                alias,
                tag: None,
                branch: None,
                commit: None,
                path: None,
                git: None,
            } => (req, alias.clone()),
            _ => {
                return Err(format!(
                    "dependency '{name}' is not a plain version requirement such as `\"^1.2\"`"
                ));
            }
        };
        let alias = match alias {
            Some(alias) => alias.to_string(),
            None => get_package_name(&name)?.to_string(),
        };
        deps.push(Dependency {
            name,
            req: req.to_string(),
            alias,
        });
    }
    deps.sort_by(|a, b| (&a.name, &a.alias).cmp(&(&b.name, &b.alias)));
    Ok(deps)
}

/// Whether two dependency lists are the same set, comparing requirements by
/// meaning rather than spelling.
pub fn same_dependencies(a: &[Dependency], b: &[Dependency]) -> bool {
    let key = |deps: &[Dependency]| -> Option<Vec<(String, String, semver::VersionReq)>> {
        let mut keyed = deps
            .iter()
            .map(|dep| {
                semver::VersionReq::parse(&dep.req)
                    .ok()
                    .map(|req| (dep.name.clone(), dep.alias.clone(), req))
            })
            .collect::<Option<Vec<_>>>()?;
        keyed.sort_by(|x, y| (&x.0, &x.1).cmp(&(&y.0, &y.1)));
        Some(keyed)
    };
    matches!((key(a), key(b)), (Some(a), Some(b)) if a == b)
}

/// The index line for the release `tag` of the package `name` in `repo`.
/// Shared by the client and the sync bot, so both hash and validate a
/// release the same way. `repo_id` is left for the bot to fill in.
pub fn describe(repo: &Repository, name: &str, tag: &str) -> Result<Entry, String> {
    let name = normalize_module_path(name)?;
    let version = git::parse_tag_version(tag)
        .ok_or_else(|| format!("tag `{tag}` is not a version such as `v1.2.0`"))?;
    if !version.build.is_empty() {
        return Err(format!(
            "tag `{tag}` has build metadata, which releases cannot have"
        ));
    }
    let commit = repo
        .find_reference(&format!("refs/tags/{tag}"))
        .and_then(|reference| reference.peel_to_commit())
        .map_err(|e| format!("cannot find tag `{tag}`: {e}"))?
        .id();
    let tree_hash = tree::hash_commit(repo, commit)?;
    let text = tree::read_text(repo, commit, MANIFEST_FILE)?
        .ok_or_else(|| format!("`{tag}` has no {MANIFEST_FILE}"))?;
    let manifest = toml::from_str::<Manifest>(&text)
        .map_err(|e| format!("cannot parse the {MANIFEST_FILE} of `{tag}`: {e}"))?;
    let deps = manifest_dependencies(&manifest)
        .map_err(|e| format!("`{tag}` cannot be published: {e}"))?;
    // Every check a client applies to the manifest. Only plain version
    // requirements are left, so nothing is read from disk.
    let normalized = manifest
        .normalize(Path::new("."), &DiskSources)
        .map_err(|e| format!("the {MANIFEST_FILE} of `{tag}` is invalid: {e}"))?;
    if normalized.path.0.as_str() != name {
        return Err(format!(
            "`{tag}` is the package '{}', not '{name}'",
            normalized.path.0
        ));
    }
    match &manifest.package.version {
        Some(manifest_version) if *manifest_version == version => {}
        Some(manifest_version) => {
            return Err(format!(
                "`{tag}` says it is version {manifest_version} in its {MANIFEST_FILE}"
            ));
        }
        None => {
            return Err(format!(
                "`{tag}` has no `version` in its {MANIFEST_FILE}; add `version = \"{version}\"`"
            ));
        }
    }
    Ok(Entry {
        schema: SCHEMA,
        version: version.to_string(),
        tag: tag.to_string(),
        commit: commit.to_string(),
        tree_hash,
        deps,
        taro: manifest.package.taro.as_ref().map(ToString::to_string),
        repo_id: None,
        yanked: false,
    })
}

#[cfg(test)]
mod tests {
    use super::{Dependency, Entry, same_dependencies};

    fn dep(name: &str, req: &str, alias: &str) -> Dependency {
        Dependency {
            name: name.into(),
            req: req.into(),
            alias: alias.into(),
        }
    }

    #[test]
    fn dependencies_compare_by_meaning_not_spelling() {
        let io = dep("github.com/acme/io", "^0.3", "io");
        assert!(same_dependencies(
            &[io.clone(), dep("github.com/acme/fs", "1.2", "fs")],
            &[dep("github.com/acme/fs", "^1.2", "fs"), io.clone()],
        ));
        assert!(!same_dependencies(
            &[io.clone()],
            &[dep("github.com/acme/io", "^0.4", "io")]
        ));
        assert!(!same_dependencies(
            &[io.clone()],
            &[dep("github.com/acme/io", "^0.3", "aio")]
        ));
        assert!(!same_dependencies(&[io.clone()], &[]));
        assert!(!same_dependencies(
            &[dep("github.com/acme/io", "not a req", "io")],
            &[io.clone()]
        ));
    }

    /// Published lines must be exactly this encoding (the index check and
    /// the sync bot both require it), so changing it breaks every index.
    #[test]
    fn the_line_encoding_never_changes() {
        let entry = Entry {
            schema: 1,
            version: "1.2.0".into(),
            tag: "v1.2.0".into(),
            commit: "c".repeat(40),
            tree_hash: "tree1:ab".into(),
            deps: vec![dep("github.com/acme/io", "^0.3", "io")],
            taro: None,
            repo_id: Some(123),
            yanked: false,
        };
        let line = format!(
            r#"{{"schema":1,"version":"1.2.0","tag":"v1.2.0","commit":"{}","tree_hash":"tree1:ab","deps":[{{"name":"github.com/acme/io","req":"^0.3","alias":"io"}}],"repo_id":123,"yanked":false}}"#,
            "c".repeat(40)
        );
        assert_eq!(serde_json::to_string(&entry).unwrap(), line);
        assert_eq!(serde_json::from_str::<Entry>(&line).unwrap(), entry);

        // The `taro` field goes after `deps`; lines without it are unchanged.
        let entry = Entry {
            taro: Some("0.1.0".into()),
            yanked: true,
            ..entry
        };
        let line = format!(
            r#"{{"schema":1,"version":"1.2.0","tag":"v1.2.0","commit":"{}","tree_hash":"tree1:ab","deps":[{{"name":"github.com/acme/io","req":"^0.3","alias":"io"}}],"taro":"0.1.0","repo_id":123,"yanked":true}}"#,
            "c".repeat(40)
        );
        assert_eq!(serde_json::to_string(&entry).unwrap(), line);
        assert_eq!(serde_json::from_str::<Entry>(&line).unwrap(), entry);
    }

    fn release(version: &str, taro: Option<&str>) -> Entry {
        Entry {
            schema: 1,
            version: version.into(),
            tag: format!("v{version}"),
            commit: "c".repeat(40),
            tree_hash: format!("tree1:{}", "a".repeat(64)),
            deps: Vec::new(),
            taro: taro.map(Into::into),
            repo_id: Some(1),
            yanked: false,
        }
    }

    #[test]
    fn selection_skips_releases_this_taro_cannot_build() {
        let listing = super::Listing {
            entries: vec![
                release("1.0.0", None),
                release("1.1.0", Some("0.1.0")),
                release("1.2.0", Some("99.0.0")),
            ],
            lines: vec![0, 1, 2],
            newer_schema: 0,
        };
        let req = |text: &str| vec![semver::VersionReq::parse(text).unwrap()];
        let selected = super::select(&listing, &req("^1"), None).unwrap();
        assert_eq!(selected.entry.version, "1.1.0");
        let note = selected.skipped_note("github.com/acme/x").expect("a note");
        assert!(note.contains("1.2.0 is written for Taro 99.0.0"), "{note}");

        let selected = super::select(&listing, &req("~1.1"), None).unwrap();
        assert!(selected.skipped.is_none());

        let err = super::select(&listing, &req("^1.2"), None).unwrap_err();
        assert!(err.contains("version 1.2.0 is written for Taro 99.0.0"), "{err}");
        // A fixed commit narrows first, so the error names its release.
        let mut fixed = listing.clone();
        fixed.entries[2].commit = "d".repeat(40);
        let at = Some(git2::Oid::from_str(&"d".repeat(40)).unwrap());
        let err = super::select(&fixed, &req("^1"), at).unwrap_err();
        assert!(err.contains("version 1.2.0 is written for Taro 99.0.0"), "{err}");
    }

    #[test]
    fn a_present_taro_field_must_be_a_version() {
        let mut line = serde_json::to_value(release("1.0.0", None)).unwrap();
        let text = serde_json::to_string(&line).unwrap();
        let listing = super::parse_listing("x.json", &text).expect("omitted means 0.1.0");
        assert_eq!(listing.entries[0].taro, None);
        line["taro"] = serde_json::Value::Null;
        let text = serde_json::to_string(&line).unwrap();
        let err = super::parse_listing("x.json", &text).unwrap_err();
        assert!(err.contains("not a version string"), "{err}");
    }

    #[test]
    fn lines_with_invalid_taro_versions_are_rejected() {
        assert!(release("1.0.0", Some("0.1.0-beta")).validate().is_err());
        assert!(release("1.0.0", Some("one")).validate().is_err());
        assert!(release("1.0.0", Some("0.1.0")).validate().is_ok());
    }
}
