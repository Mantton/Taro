use crate::compile::config::PackageKind;
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, io::Read, path::Path};

pub const LOCKFILE_VERSION: u32 = 4;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LockFile {
    pub version: u32,
    pub generated_by: String,
    /// The root package's edges.
    #[serde(default)]
    pub root: LockRoot,
    #[serde(default)]
    pub package: Vec<LockPackage>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct LockRoot {
    #[serde(default)]
    pub deps: BTreeMap<String, LockEdge>,
}

/// A dependency of one package: the node its alias resolved to, and the
/// normalized request that chose it, so editing a request is drift.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct LockEdge {
    pub node: String,
    pub request: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LockPackage {
    pub node: String,
    pub name: String,
    pub kind: PackageKind,
    pub no_std_prelude: bool,
    pub source_type: LockSourceType,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub url: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    pub requests: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub revision: Option<String>,
    /// The exact tag the revision was selected through, such as `v1.2.0`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tag: Option<String>,
    /// The selected manifest's `version`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub version: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tree_hash: Option<String>,
    #[serde(default)]
    pub deps: BTreeMap<String, LockEdge>,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum LockSourceType {
    Git,
    Path,
    /// Resolved through the package index.
    Index,
}

impl LockFile {
    pub fn new() -> Self {
        Self {
            version: LOCKFILE_VERSION,
            generated_by: format!("taro {}", env!("CARGO_PKG_VERSION")),
            root: LockRoot::default(),
            package: Vec::new(),
        }
    }

    pub fn normalized(mut self) -> Self {
        self.package.sort_by(|a, b| a.node.cmp(&b.node));
        for package in &mut self.package {
            package.requests.sort();
            package.requests.dedup();
        }
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoadError {
    /// Written by an older taro; its hashes cannot be checked any more, so it
    /// has to be regenerated.
    Outdated(i64),
    Invalid(String),
}

impl std::fmt::Display for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LoadError::Outdated(version) => write!(
                f,
                "lockfile version {version} is no longer supported (expected {LOCKFILE_VERSION})"
            ),
            LoadError::Invalid(message) => f.write_str(message),
        }
    }
}

pub fn load(path: &Path) -> Result<Option<LockFile>, LoadError> {
    match read_text(path).map_err(LoadError::Invalid)? {
        Some(text) => parse(path, &text).map(Some),
        None => Ok(None),
    }
}

/// The text of the lockfile at `path`, or `None` when there is none. Anything
/// but a regular file is an error: reading a FIFO could wait forever.
pub fn read_text(path: &Path) -> Result<Option<String>, String> {
    let fail =
        |e: &dyn std::fmt::Display| format!("failed to read lockfile '{}': {}", path.display(), e);
    match crate::compile::source::open_regular_file(path) {
        Ok(mut file) => {
            let mut text = String::new();
            file.read_to_string(&mut text).map_err(|e| fail(&e))?;
            Ok(Some(text))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(fail(&e)),
    }
}

/// Parses the text of the lockfile at `path`, which names it in errors.
pub fn parse(path: &Path, text: &str) -> Result<LockFile, LoadError> {
    let invalid = |e: &dyn std::fmt::Display| {
        LoadError::Invalid(format!("failed to parse lockfile '{}': {}", path.display(), e))
    };
    let value = toml::from_str::<toml::Value>(text).map_err(|e| invalid(&e))?;
    let version = value
        .get("version")
        .and_then(toml::Value::as_integer)
        .ok_or_else(|| invalid(&"missing version"))?;
    if version < i64::from(LOCKFILE_VERSION) {
        return Err(LoadError::Outdated(version));
    }
    if version != i64::from(LOCKFILE_VERSION) {
        return Err(LoadError::Invalid(format!(
            "unsupported lockfile version {} (expected {}); it was written by a newer taro",
            version, LOCKFILE_VERSION
        )));
    }

    let lock = value.try_into::<LockFile>().map_err(|e| invalid(&e))?;

    Ok(lock.normalized())
}

/// The text of `lock` as the lockfile at `path` holds it.
pub fn encode(path: &Path, lock: &LockFile) -> Result<String, String> {
    toml::to_string_pretty(&lock.clone().normalized())
        .map_err(|e| format!("failed to encode lockfile '{}': {}", path.display(), e))
}

/// Replaces the lockfile at `path` whole, so a concurrent reader sees either
/// the old lock or the new one.
pub fn write(path: &Path, lock: &LockFile) -> Result<(), String> {
    let target = replaced_file(path);
    let staged = stage(&target, &encode(path, lock)?)?;
    std::fs::rename(&staged, &target).map_err(|e| {
        let _ = std::fs::remove_file(&staged);
        format!("failed to write lockfile '{}': {}", path.display(), e)
    })
}

/// The file that replacing `path` replaces: a symlink's target, so the link
/// stays in place.
pub fn replaced_file(path: &Path) -> std::path::PathBuf {
    let mut path = path.to_path_buf();
    // A link whose target does not exist yet is followed too, so the first
    // write creates the target. The bound stops symlink loops.
    for _ in 0..40 {
        if let Ok(canonical) = std::fs::canonicalize(&path) {
            return canonical;
        }
        match std::fs::read_link(&path) {
            Ok(target) => {
                path = match path.parent() {
                    Some(parent) => parent.join(target),
                    None => target,
                };
            }
            Err(_) => return path,
        }
    }
    path
}

/// Writes `text` to a new sibling of `path`, with `path`'s permissions, to be
/// renamed over it.
pub fn stage(path: &Path, text: &str) -> Result<std::path::PathBuf, String> {
    // Built from the name's bytes: a lossy spelling could give two files
    // the same staging name.
    let mut name = std::ffi::OsString::from(".");
    name.push(path.file_name().unwrap_or_default());
    name.push(format!(".{}.tmp", std::process::id()));
    let staged = path.with_file_name(name);
    let existing = std::fs::metadata(path).ok();
    let written = create_private(&staged, existing.is_some()).and_then(|mut file| {
        use std::io::Write;
        // Given the destination's mode before any byte is written, so the
        // contents are never readable more widely than the file they replace.
        if let Some(existing) = &existing {
            file.set_permissions(existing.permissions())?;
        }
        file.write_all(text.as_bytes())?;
        file.sync_all()
    });
    written.map_err(|e| {
        let _ = std::fs::remove_file(&staged);
        format!("failed to write '{}': {}", staged.display(), e)
    })?;
    Ok(staged)
}

/// Creates `path`, which must not exist. When it replaces an existing file
/// (`private`), it starts readable only by its owner until that file's mode
/// is copied.
fn create_private(path: &Path, private: bool) -> std::io::Result<std::fs::File> {
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    if private {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    #[cfg(not(unix))]
    let _ = private;
    match options.open(path) {
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            // Left by an earlier process with this ID that died.
            std::fs::remove_file(path)?;
            options.open(path)
        }
        result => result,
    }
}

/// Whether two locks select the same packages. `generated_by` records which
/// Taro wrote a lock, not what it selects, so a lock written by another
/// compatible Taro is not out of date.
pub fn equivalent(a: &LockFile, b: &LockFile) -> bool {
    let content = |lock: &LockFile| {
        let mut lock = lock.clone().normalized();
        lock.generated_by.clear();
        lock
    };
    content(a) == content(b)
}

/// A path dependency's location as the lock records it: relative to the
/// lockfile's directory with `/` separators, so a committed lock stays valid
/// wherever the checkout lives. Both paths must be canonical.
pub fn lock_relative_path(lock_dir: &Path, abs_path: &Path) -> String {
    let base: Vec<_> = lock_dir.components().collect();
    let target: Vec<_> = abs_path.components().collect();
    let common = base
        .iter()
        .zip(&target)
        .take_while(|(base, target)| base == target)
        .count();
    let parts: Vec<String> = std::iter::repeat_n("..".to_string(), base.len() - common)
        .chain(
            target[common..]
                .iter()
                .map(|part| part.as_os_str().to_string_lossy().into_owned()),
        )
        .collect();
    if parts.is_empty() {
        ".".into()
    } else {
        parts.join("/")
    }
}

/// `relative_path` is the dependency's [`lock_relative_path`].
pub fn node_from_path(name: &str, relative_path: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"path\0");
    hasher.update(name.as_bytes());
    hasher.update(b"\0");
    hasher.update(relative_path.as_bytes());
    short_hash(&hasher.finalize())
}

pub fn node_from_git(name: &str, canonical_url: &str, revision: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"git\0");
    hasher.update(name.as_bytes());
    hasher.update(b"\0");
    hasher.update(canonical_url.as_bytes());
    hasher.update(b"\0");
    hasher.update(revision.as_bytes());
    short_hash(&hasher.finalize())
}

/// The package store directory for `package_name`. Commits are fetched into
/// one bare repository per package whatever URL they came from, because each
/// is verified by its tree hash.
pub fn store_key(package_name: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"store\0");
    hasher.update(package_name.as_bytes());
    short_hash(&hasher.finalize())
}

fn short_hash(value: &blake3::Hash) -> String {
    value.to_hex().to_string().chars().take(16).collect()
}

#[cfg(test)]
mod tests {
    use super::{
        LockEdge, LockFile, LockPackage, LockSourceType, equivalent, lock_relative_path, write,
    };
    use crate::compile::config::PackageKind;
    use crate::test_support::TempDir;
    use std::{collections::BTreeMap, path::Path};

    #[test]
    fn path_dependencies_are_recorded_relative_to_the_lockfile() {
        let root = Path::new("/work/app");
        assert_eq!(lock_relative_path(root, Path::new("/work/dep")), "../dep");
        assert_eq!(lock_relative_path(root, Path::new("/work/app/vendor/dep")), "vendor/dep");
        assert_eq!(lock_relative_path(root, Path::new("/other/dep")), "../../other/dep");
        assert_eq!(lock_relative_path(root, root), ".");
    }

    #[test]
    fn lockfile_round_trip_preserves_semantics() {
        let mut file = LockFile::new();
        file.package.push(LockPackage {
            node: "b".into(),
            name: "github.com/example/b".into(),
            kind: PackageKind::Library,
            no_std_prelude: false,
            source_type: LockSourceType::Git,
            url: Some("https://github.com/example/b.git".into()),
            path: None,
            requests: vec!["tag:v1.0.0".into(), "version:^1.0".into()],
            revision: Some("0123456789abcdef0123456789abcdef01234567".into()),
            tag: Some("v1.0.0".into()),
            version: Some("1.0.0".into()),
            tree_hash: Some("tree1:abc".into()),
            deps: BTreeMap::new(),
        });
        file.package.push(LockPackage {
            node: "a".into(),
            name: "github.com/example/a".into(),
            kind: PackageKind::Library,
            no_std_prelude: false,
            source_type: LockSourceType::Path,
            url: None,
            path: Some("/tmp/a".into()),
            requests: vec!["path".into()],
            revision: None,
            tag: None,
            version: None,
            tree_hash: None,
            deps: [("b".to_string(), LockEdge { node: "b".into(), request: "version:^1.0".into() })]
                .into_iter()
                .collect(),
        });
        file.root.deps.insert(
            "a".into(),
            LockEdge {
                node: "a".into(),
                request: "path".into(),
            },
        );

        let root = TempDir::new("lockfile");
        let path = root.join("package.lock");

        write(&path, &file).expect("write");
        let loaded = super::load(&path).expect("load").expect("exists");
        assert!(equivalent(&file, &loaded));
    }

    #[test]
    fn locks_from_other_taro_versions_are_not_drift() {
        let mut written = LockFile::new();
        written.generated_by = "taro 0.0.9".into();
        assert!(equivalent(&written, &LockFile::new()));
    }

    #[test]
    fn lockfile_reports_older_versions_as_outdated() {
        let root = TempDir::new("lockfile");
        let path = root.join("package.lock");
        std::fs::write(
            &path,
            "version = 1\ngenerated_by = \"taro 0.1.0\"\n\n[[package]]\nnode = \"dep\"\nname = \"github.com/example/dep\"\nkind = \"library\"\nno_std_prelude = false\nsource_type = \"git\"\nurl = \"https://github.com/example/dep.git\"\nrequested = \"tag:v1.0.0\"\nrevision = \"0123456789abcdef0123456789abcdef01234567\"\n",
        )
        .expect("write v1");

        let err = super::load(&path).expect_err("v1 should fail");
        assert_eq!(err, super::LoadError::Outdated(1));
    }
}
