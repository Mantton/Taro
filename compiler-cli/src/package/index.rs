//! The package index: a Git repository holding one file of JSON lines per
//! package, each line a released version. The client keeps a bare clone in
//! the package cache and only ever fast-forwards it. See
//! `docs/design/package-index.md` sections 3 and 7.

use crate::package::{git, tree, utils::cache_home};
use compiler::{
    constants::MANIFEST_FILE,
    package::{
        manifest::{Manifest, ManifestDependency},
        utils::{get_package_name, normalize_module_path},
    },
};
use git2::{Oid, Repository};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

/// Where the public index lives unless `TARO_INDEX` names another URL.
pub const DEFAULT_URL: &str = "https://github.com/Mantton/taro-index.git";
pub const URL_VARIABLE: &str = "TARO_INDEX";
const SCHEMA: u32 = 1;
const BRANCH: &str = "refs/heads/main";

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
    /// The GitHub repository ID, pinned by the sync bot when the package is
    /// first published. `describe` cannot know it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repo_id: Option<u64>,
    pub yanked: bool,
}

impl Entry {
    pub fn version(&self) -> Result<semver::Version, String> {
        semver::Version::parse(&self.version)
            .map_err(|e| format!("invalid index version '{}': {e}", self.version))
    }

    pub fn revision(&self) -> Result<Oid, String> {
        Oid::from_str(&self.commit)
            .map_err(|e| format!("invalid index commit '{}': {e}", self.commit))
    }
}

/// A local copy of the index.
pub struct Index {
    repo: Repository,
}

fn local_path(url: &str) -> Result<PathBuf, String> {
    let digest = blake3::hash(url.as_bytes()).to_hex();
    Ok(cache_home()?.join("index").join(&digest[..16]))
}

impl Index {
    /// The local copy as last fetched, without touching the network.
    pub fn open_local(url: &str) -> Option<Index> {
        let repo = Repository::open_bare(local_path(url).ok()?).ok()?;
        repo.find_reference(BRANCH).ok()?;
        Some(Index { repo })
    }

    /// Fetches the index from `url`. The new state must descend from the
    /// last one fetched: the index is append-only, so a rewritten history is
    /// refused rather than trusted. The caller holds the package cache lock.
    pub fn refresh(url: &str) -> Result<Index, String> {
        let path = local_path(url)?;
        let repo = if path.exists() {
            Repository::open_bare(&path)
        } else {
            std::fs::create_dir_all(&path)
                .map_err(|e| format!("cannot create '{}': {e}", path.display()))?;
            Repository::init_bare(&path)
        }
        .map_err(|e| format!("cannot open the index copy at '{}': {e}", path.display()))?;

        let fetched_ref = "refs/taro/fetched";
        git::fetch(&repo, url, &format!("+{BRANCH}:{fetched_ref}"), false)
            .map_err(|e| format!("cannot fetch '{url}': {}", e.message()))?;
        let fetched = repo
            .refname_to_id(fetched_ref)
            .map_err(|e| format!("'{url}' has no main branch: {e}"))?;
        if let Ok(current) = repo.refname_to_id(BRANCH)
            && current != fetched
            && !repo.graph_descendant_of(fetched, current).unwrap_or(false)
        {
            return Err(format!(
                "'{url}' rewrote its history (main moved from {current} to {fetched}, which does \
                 not descend from it); refusing to use it. If the index really was reset, \
                 delete '{}' and retry",
                path.display()
            ));
        }
        repo.reference(BRANCH, fetched, true, "index refresh")
            .map_err(|e| format!("cannot update the index copy: {e}"))?;
        Ok(Index { repo })
    }

    /// Every version of `package` the index lists, or `None` if it lists no
    /// version of it.
    pub fn versions(&self, package: &str) -> Result<Option<Vec<Entry>>, String> {
        let head = self
            .repo
            .refname_to_id(BRANCH)
            .map_err(|e| format!("the index copy has no main branch: {e}"))?;
        let Some(text) = tree::read_text(&self.repo, head, &format!("{package}.json"))? else {
            return Ok(None);
        };
        let mut entries = Vec::new();
        for (number, line) in text.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            let entry: Entry = serde_json::from_str(line).map_err(|e| {
                format!(
                    "the index entry {package}.json:{} is invalid: {e}",
                    number + 1
                )
            })?;
            if entry.schema != SCHEMA {
                return Err(format!(
                    "the index entry {package}.json:{} uses schema {}; this taro reads schema {SCHEMA}",
                    number + 1,
                    entry.schema
                ));
            }
            entries.push(entry);
        }
        Ok((!entries.is_empty()).then_some(entries))
    }
}

/// The highest non-yanked version satisfying every requirement.
pub fn select<'e>(entries: &'e [Entry], reqs: &[semver::VersionReq]) -> Result<&'e Entry, String> {
    let mut best: Option<(semver::Version, &Entry)> = None;
    for entry in entries.iter().filter(|entry| !entry.yanked) {
        let version = entry.version()?;
        if !reqs.iter().all(|req| req.matches(&version)) {
            continue;
        }
        if best
            .as_ref()
            .is_none_or(|(current, _)| version.cmp_precedence(current).is_gt())
        {
            best = Some((version, entry));
        }
    }
    best.map(|(_, entry)| entry).ok_or_else(|| {
        format!(
            "no published version satisfies {}",
            reqs.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    })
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
                    "dependency '{name}' must be a plain version requirement, such as \
                     `\"^1.2\"`, to be published"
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
    let commit = repo
        .revparse_single(&format!("refs/tags/{tag}"))
        .and_then(|object| object.peel_to_commit())
        .map_err(|e| format!("cannot find tag `{tag}`: {e}"))?
        .id();
    let tree_hash = tree::hash_commit(repo, commit)?;
    let text = tree::read_text(repo, commit, MANIFEST_FILE)?
        .ok_or_else(|| format!("`{tag}` has no {MANIFEST_FILE}"))?;
    let manifest = toml::from_str::<Manifest>(&text)
        .map_err(|e| format!("cannot parse the {MANIFEST_FILE} of `{tag}`: {e}"))?;
    let manifest_name = normalize_module_path(&manifest.package.name)?;
    if manifest_name != name {
        return Err(format!(
            "`{tag}` is the package '{manifest_name}', not '{name}'"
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
        deps: manifest_dependencies(&manifest)?,
        repo_id: None,
        yanked: false,
    })
}
