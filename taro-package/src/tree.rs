//! Package source trees: the canonical tree hash, the rules a package tree
//! must satisfy, and installation from raw Git blobs.
//!
//! The hash is computed from Git objects, and installed sources are written
//! as the exact blob bytes, so a verified installed directory hashes to the
//! same value. See `docs/design/package-index.md` section 4.

use git2::{ObjectType, Oid, Repository};
use std::{
    collections::HashMap,
    io::Read,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};
use unicode_normalization::UnicodeNormalization;

/// Prefix of every tree hash this version computes. A future scheme gets a
/// new prefix, so stored hashes never become ambiguous.
pub const SCHEME: &str = "tree1";

const REGULAR: &str = "100644";
/// Directories a package may nest. Reading a tree recurses once per level,
/// so a deeper one, which compresses to almost nothing, could exhaust the
/// stack.
const MAX_DEPTH: usize = 64;
const EXECUTABLE: &str = "100755";

/// One file of a package tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// `/`-separated path relative to the package root.
    pub path: String,
    pub executable: bool,
    pub blob: Oid,
}

/// The files of `commit`'s tree in canonical order, after applying the tree
/// rules: no submodules, no symlinks, no unsafe paths, and no two paths that
/// name the same file on a case- or normalization-insensitive filesystem.
pub fn entries(repo: &Repository, commit: Oid) -> Result<Vec<Entry>, String> {
    entries_within(repo, commit, Budget::default())
}

/// How much of a tree [`entries_within`] reads before refusing it. Git trees
/// share subtrees, so a small download can name far more paths than it
/// stores; the budget is spent while reading, never after.
#[derive(Debug, Clone, Copy)]
pub struct Budget {
    /// Files and directories.
    pub entries: usize,
    /// Bytes of all their paths.
    pub path_bytes: usize,
}

impl Default for Budget {
    fn default() -> Budget {
        Budget {
            entries: 1_000_000,
            path_bytes: 256 << 20,
        }
    }
}

/// [`entries`], refusing a tree larger than `budget`.
pub fn entries_within(repo: &Repository, commit: Oid, budget: Budget) -> Result<Vec<Entry>, String> {
    let tree = repo
        .find_commit(commit)
        .and_then(|commit| commit.tree())
        .map_err(|e| format!("cannot read the tree of commit {commit}: {e}"))?;
    let mut entries = Vec::new();
    let mut left = budget;
    collect(repo, &tree, "", &mut entries, &mut left)?;
    let paths: Vec<&str> = entries.iter().map(|entry| entry.path.as_str()).collect();
    check_collisions(&paths)?;
    entries.sort_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    Ok(entries)
}

fn collect(
    repo: &Repository,
    tree: &git2::Tree<'_>,
    prefix: &str,
    out: &mut Vec<Entry>,
    left: &mut Budget,
) -> Result<(), String> {
    for item in tree.iter() {
        let name = item
            .name()
            .map_err(|_| format!("a path in '{prefix}' is not valid UTF-8"))?;
        let path_len = prefix.len() + 1 + name.len();
        if left.entries == 0 || left.path_bytes < path_len {
            return Err("it has too many files and directories to read".to_string());
        }
        left.entries -= 1;
        left.path_bytes -= path_len;
        let path = if prefix.is_empty() {
            name.to_string()
        } else {
            format!("{prefix}/{name}")
        };
        check_component(name, &path)?;
        match item.filemode() {
            0o040000 => {
                if path.matches('/').count() + 1 >= MAX_DEPTH {
                    return Err(format!(
                        "'{path}' is nested more than {MAX_DEPTH} directories deep"
                    ));
                }
                let subtree = repo
                    .find_tree(item.id())
                    .map_err(|e| format!("cannot read directory '{path}': {e}"))?;
                collect(repo, &subtree, &path, out, left)?;
            }
            0o100644 | 0o100664 => out.push(Entry {
                path,
                executable: false,
                blob: item.id(),
            }),
            0o100755 => out.push(Entry {
                path,
                executable: true,
                blob: item.id(),
            }),
            0o120000 => return Err(format!("'{path}' is a symlink; packages cannot contain symlinks")),
            0o160000 => {
                return Err(format!(
                    "'{path}' is a submodule; packages cannot contain submodules"
                ));
            }
            mode => return Err(format!("'{path}' has unsupported Git mode {mode:o}")),
        }
    }
    Ok(())
}

fn check_component(name: &str, path: &str) -> Result<(), String> {
    let unsafe_name = name.is_empty()
        || name == "."
        || name == ".."
        || name.eq_ignore_ascii_case(".git")
        || name.contains('\\')
        || name.chars().any(char::is_control);
    if unsafe_name {
        Err(format!("'{path}' is not a safe package path"))
    } else {
        Ok(())
    }
}

/// Rejects paths, including directory prefixes, that differ but name the same
/// entry once case and Unicode normalization are ignored (as on macOS).
fn check_collisions(paths: &[&str]) -> Result<(), String> {
    let mut seen = HashMap::<String, &str>::new();
    for path in paths {
        for (end, _) in path.match_indices('/').chain(std::iter::once((path.len(), ""))) {
            let prefix = &path[..end];
            let folded: String = prefix.nfd().collect::<String>().to_lowercase().nfc().collect();
            match seen.get(&folded) {
                Some(existing) if *existing != prefix => {
                    return Err(format!(
                        "'{existing}' and '{prefix}' name the same file on case-insensitive filesystems"
                    ));
                }
                Some(_) => {}
                None => {
                    seen.insert(folded, prefix);
                }
            }
        }
    }
    Ok(())
}

/// Accumulates the canonical hash. Entries must arrive in canonical order.
struct Hasher(blake3::Hasher);

impl Hasher {
    fn new() -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"taro-tree-v1\0");
        Self(hasher)
    }

    fn entry(&mut self, path: &str, executable: bool, content: &[u8]) {
        let mode = if executable { EXECUTABLE } else { REGULAR };
        self.0.update(mode.as_bytes());
        self.0.update(&(path.len() as u64).to_le_bytes());
        self.0.update(path.as_bytes());
        self.0.update(&(content.len() as u64).to_le_bytes());
        self.0.update(content);
    }

    fn finish(self) -> String {
        format!("{SCHEME}:{}", self.0.finalize().to_hex())
    }
}

/// The canonical hash of `commit`'s tree, read from Git objects.
pub fn hash_commit(repo: &Repository, commit: Oid) -> Result<String, String> {
    hash_entries(repo, &entries(repo, commit)?)
}

pub fn hash_entries(repo: &Repository, entries: &[Entry]) -> Result<String, String> {
    let mut hasher = Hasher::new();
    for entry in entries {
        let blob = find_blob(repo, entry)?;
        hasher.entry(&entry.path, entry.executable, blob.content());
    }
    Ok(hasher.finish())
}

fn find_blob<'r>(repo: &'r Repository, entry: &Entry) -> Result<git2::Blob<'r>, String> {
    repo.find_blob(entry.blob)
        .map_err(|e| format!("cannot read '{}': {e}", entry.path))
}

/// The canonical hash of an installed source directory. Symlinks are
/// rejected without being followed; empty directories carry no content.
pub fn hash_installed(root: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    walk_installed(root, root, &mut files)?;
    files.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let mut hasher = Hasher::new();
    let mut content = Vec::new();
    for (path, executable) in files {
        content.clear();
        std::fs::File::open(root.join(&path))
            .and_then(|mut file| file.read_to_end(&mut content))
            .map_err(|e| format!("cannot read '{}': {e}", root.join(&path).display()))?;
        hasher.entry(&path, executable, &content);
    }
    Ok(hasher.finish())
}

fn walk_installed(
    root: &Path,
    current: &Path,
    out: &mut Vec<(String, bool)>,
) -> Result<(), String> {
    let entries = std::fs::read_dir(current)
        .map_err(|e| format!("cannot read directory '{}': {e}", current.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read '{}': {e}", current.display()))?;
        let path = entry.path();
        let metadata = std::fs::symlink_metadata(&path)
            .map_err(|e| format!("cannot stat '{}': {e}", path.display()))?;
        if metadata.is_dir() {
            walk_installed(root, &path, out)?;
        } else if metadata.is_file() {
            let relative = path
                .strip_prefix(root)
                .ok()
                .and_then(Path::to_str)
                .ok_or_else(|| format!("'{}' is not a valid package path", path.display()))?;
            let executable = metadata.permissions().mode() & 0o111 != 0;
            out.push((relative.to_string(), executable));
        } else {
            return Err(format!(
                "'{}' is not a regular file or directory",
                path.display()
            ));
        }
    }
    Ok(())
}

/// Writes `entries` into the new directory `destination` as raw blob bytes
/// and recorded modes. No checkout filters, line-ending conversion or `ident`
/// expansion apply.
pub fn write_entries(
    repo: &Repository,
    entries: &[Entry],
    destination: &Path,
) -> Result<(), String> {
    std::fs::create_dir_all(destination)
        .map_err(|e| format!("cannot create '{}': {e}", destination.display()))?;
    for entry in entries {
        let target: PathBuf = destination.join(&entry.path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create '{}': {e}", parent.display()))?;
        }
        let blob = find_blob(repo, entry)?;
        std::fs::write(&target, blob.content())
            .map_err(|e| format!("cannot write '{}': {e}", target.display()))?;
        // Set the mode explicitly so the umask cannot change it.
        let mode = if entry.executable { 0o755 } else { 0o644 };
        std::fs::set_permissions(&target, std::fs::Permissions::from_mode(mode))
            .map_err(|e| format!("cannot set the mode of '{}': {e}", target.display()))?;
    }
    Ok(())
}

/// The UTF-8 text of `path` in `commit`'s tree, if it is a regular file.
pub fn read_text(repo: &Repository, commit: Oid, path: &str) -> Result<Option<String>, String> {
    let tree = repo
        .find_commit(commit)
        .and_then(|commit| commit.tree())
        .map_err(|e| format!("cannot read the tree of commit {commit}: {e}"))?;
    let Ok(entry) = tree.get_path(Path::new(path)) else {
        return Ok(None);
    };
    if entry.kind() != Some(ObjectType::Blob) {
        return Ok(None);
    }
    let blob = repo
        .find_blob(entry.id())
        .map_err(|e| format!("cannot read '{path}': {e}"))?;
    String::from_utf8(blob.content().to_vec())
        .map(Some)
        .map_err(|_| format!("'{path}' is not valid UTF-8"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::TempDir;

    /// Commits `files` (path, content, mode) as the whole tree of a new commit.
    fn commit(repo: &Repository, files: &[(&str, &[u8], i32)]) -> Oid {
        let mut index = git2::Index::new().expect("index");
        for (path, content, mode) in files {
            let blob = repo.blob(content).expect("blob");
            let entry = git2::IndexEntry {
                ctime: git2::IndexTime::new(0, 0),
                mtime: git2::IndexTime::new(0, 0),
                dev: 0,
                ino: 0,
                mode: *mode as u32,
                uid: 0,
                gid: 0,
                file_size: content.len() as u32,
                id: blob,
                flags: 0,
                flags_extended: 0,
                path: path.as_bytes().to_vec(),
            };
            index.add(&entry).expect("add entry");
        }
        let tree = index.write_tree_to(repo).expect("tree");
        let tree = repo.find_tree(tree).expect("find tree");
        let signature = git2::Signature::now("Taro Test", "taro@example.com").expect("signature");
        repo.commit(None, &signature, &signature, "tree", &tree, &[])
            .expect("commit")
    }

    fn repo() -> (TempDir, Repository) {
        let dir = TempDir::new("tree");
        let repo = Repository::init_bare(&dir).expect("repo");
        (dir, repo)
    }

    #[test]
    fn file_boundaries_and_modes_change_the_hash() {
        let (_dir, repo) = repo();
        // The old directory hash joined entries with NUL bytes, so a file
        // whose content spelled out a second entry hashed like two files.
        let two_files = commit(&repo, &[("a", b"x", 0o100644), ("b", b"y", 0o100644)]);
        let one_file = commit(&repo, &[("a", b"x\0file\0b\0y", 0o100644)]);
        assert_ne!(
            hash_commit(&repo, two_files).unwrap(),
            hash_commit(&repo, one_file).unwrap()
        );

        let regular = commit(&repo, &[("run.sh", b"echo", 0o100644)]);
        let executable = commit(&repo, &[("run.sh", b"echo", 0o100755)]);
        assert_ne!(
            hash_commit(&repo, regular).unwrap(),
            hash_commit(&repo, executable).unwrap()
        );
        assert!(hash_commit(&repo, regular).unwrap().starts_with("tree1:"));
    }

    #[test]
    fn installed_sources_hash_like_their_commit() {
        let (dir, repo) = repo();
        let revision = commit(
            &repo,
            &[
                ("package.toml", b"[package]\n", 0o100644),
                ("src/lib.tr", b"line\r\n", 0o100644),
                ("tools/gen.sh", b"#!/bin/sh\n", 0o100755),
            ],
        );
        let install = dir.join("install");
        let entries = entries(&repo, revision).unwrap();
        write_entries(&repo, &entries, &install).unwrap();
        assert_eq!(
            std::fs::read(install.join("src/lib.tr")).unwrap(),
            b"line\r\n",
            "installs keep raw bytes"
        );
        assert_eq!(
            hash_installed(&install).unwrap(),
            hash_commit(&repo, revision).unwrap()
        );

        std::fs::set_permissions(
            install.join("tools/gen.sh"),
            std::fs::Permissions::from_mode(0o644),
        )
        .unwrap();
        assert_ne!(
            hash_installed(&install).unwrap(),
            hash_commit(&repo, revision).unwrap(),
            "a lost executable bit is detected"
        );
    }

    #[test]
    fn verification_rejects_symlinks_without_following_them() {
        let dir = TempDir::new("tree-symlink");
        std::fs::write(dir.join("real.tr"), b"x").unwrap();
        std::os::unix::fs::symlink("real.tr", dir.join("link.tr")).unwrap();
        let error = hash_installed(&dir).unwrap_err();
        assert!(error.contains("not a regular file"), "{error}");
    }

    #[test]
    fn unsafe_trees_are_rejected() {
        let (_dir, repo) = repo();
        let cases: &[(&[(&str, &[u8], i32)], &str)] = &[
            (&[("link", b"target", 0o120000)], "symlink"),
            (&[("vendor", b"", 0o160000)], "submodule"),
            (&[("README", b"a", 0o100644), ("readme", b"b", 0o100644)], "same file"),
            (&[("Src/a.tr", b"a", 0o100644), ("src/b.tr", b"b", 0o100644)], "same file"),
            (
                &[("caf\u{e9}.tr", b"a", 0o100644), ("cafe\u{301}.tr", b"b", 0o100644)],
                "same file",
            ),
        ];
        for (files, expected) in cases {
            let revision = commit(&repo, files);
            let error = hash_commit(&repo, revision).unwrap_err();
            assert!(error.contains(expected), "{files:?}: {error}");
        }

        // Git tools refuse to create these paths, but a remote can still
        // send them, so write the tree objects directly.
        let blob = repo.blob(b"a").unwrap();
        for name in [".GIT", "..", "a\\b"] {
            let inner = raw_tree(&repo, &[("100644", "config", blob)]);
            let outer = raw_tree(&repo, &[("40000", name, inner)]);
            let tree = repo.find_tree(outer).unwrap();
            let signature = git2::Signature::now("Taro Test", "taro@example.com").unwrap();
            let revision = repo
                .commit(None, &signature, &signature, "raw", &tree, &[])
                .unwrap();
            let error = hash_commit(&repo, revision).unwrap_err();
            assert!(error.contains("not a safe package path"), "{name}: {error}");
        }
    }

    #[test]
    fn shared_subtrees_cannot_expand_past_the_budget() {
        // Twenty levels of a directory holding its child twice name a million
        // paths with twenty-one objects.
        let (_dir, repo) = repo();
        let blob = repo.blob(b"a").unwrap();
        let mut tree = raw_tree(&repo, &[("100644", "leaf", blob)]);
        for _ in 0..20 {
            tree = raw_tree(&repo, &[("40000", "a", tree), ("40000", "b", tree)]);
        }
        let signature = git2::Signature::now("Taro Test", "taro@example.com").unwrap();
        let tree = repo.find_tree(tree).unwrap();
        let revision = repo
            .commit(None, &signature, &signature, "wide", &tree, &[])
            .unwrap();
        let budget = Budget {
            entries: 10_000,
            ..Budget::default()
        };
        let error = entries_within(&repo, revision, budget).unwrap_err();
        assert!(error.contains("too many files"), "{error}");
    }

    #[test]
    fn deeply_nested_trees_are_rejected() {
        // Nested trees compress to a few bytes each, so a remote can send
        // one deep enough to overflow the stack; reading it must fail cleanly.
        let (_dir, repo) = repo();
        let blob = repo.blob(b"a").unwrap();
        let mut tree = raw_tree(&repo, &[("100644", "leaf", blob)]);
        for _ in 0..1_000 {
            tree = raw_tree(&repo, &[("40000", "d", tree)]);
        }
        let signature = git2::Signature::now("Taro Test", "taro@example.com").unwrap();
        let tree = repo.find_tree(tree).unwrap();
        let revision = repo
            .commit(None, &signature, &signature, "deep", &tree, &[])
            .unwrap();
        let error = hash_commit(&repo, revision).unwrap_err();
        assert!(error.contains("directories deep"), "{error}");

        let mut shallow = raw_tree(&repo, &[("100644", "leaf", blob)]);
        for _ in 0..(MAX_DEPTH - 1) {
            shallow = raw_tree(&repo, &[("40000", "d", shallow)]);
        }
        let tree = repo.find_tree(shallow).unwrap();
        let revision = repo
            .commit(None, &signature, &signature, "ok", &tree, &[])
            .unwrap();
        hash_commit(&repo, revision).expect("the deepest allowed tree");
    }

    fn raw_tree(repo: &Repository, entries: &[(&str, &str, Oid)]) -> Oid {
        let mut bytes = Vec::new();
        for (mode, name, id) in entries {
            bytes.extend_from_slice(format!("{mode} {name}\0").as_bytes());
            bytes.extend_from_slice(id.as_bytes());
        }
        repo.odb()
            .unwrap()
            .write(ObjectType::Tree, &bytes)
            .unwrap()
    }
}
