//! The dependency commands: `taro add`, `taro remove` and `taro update`.
//!
//! Each holds the project lock from reading the manifest until both files are
//! replaced, resolves the proposed manifest before changing anything, and
//! then replaces the lockfile and the manifest, in that order.

use crate::package::{
    lines::Line,
    lockfile::{self, LockFile, LockPackage},
    sync::{self, Update},
    utils::derive_git_url,
};
use compiler::{
    compile::source::{DiskSources, SourceProvider},
    constants::{LOCK_FILE, MANIFEST_FILE},
    error::ReportedError,
    package::{
        manifest::{check_alias, check_transport, read_declared},
        utils::{get_package_name, normalize_module_path},
    },
};
use rustc_hash::FxHashSet;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};
use toml_edit::{DocumentMut, InlineTable, Item, Table, TableLike, Value};

/// What `taro add` adds.
#[derive(Clone, Debug, Default)]
pub struct Addition {
    /// `<name>[@<requirement>]`; optional with `path`, which names it.
    pub spec: Option<String>,
    pub alias: Option<String>,
    pub path: Option<PathBuf>,
    pub git: Option<String>,
    pub tag: Option<String>,
    pub branch: Option<String>,
    pub commit: Option<String>,
    /// Replace a requirement of the same package.
    pub force: bool,
}

/// Adds a dependency to the project at `root`. Returns what to print.
pub fn add(root: &Path, addition: &Addition) -> Result<Vec<String>, ReportedError> {
    edit(root, |root, text| {
        propose_add(root, text, addition, sync::newest_release).map(|proposal| {
            (
                Some(proposal.manifest),
                Update::Nothing,
                Some(proposal.summary),
            )
        })
    })
}

/// Removes the dependency named `target`, by package name or alias.
pub fn remove(root: &Path, target: &str) -> Result<Vec<String>, ReportedError> {
    edit(root, |_, text| {
        propose_remove(text, target).map(|proposal| {
            (
                Some(proposal.manifest),
                Update::Nothing,
                Some(proposal.summary),
            )
        })
    })
}

/// Resolves the named packages again, or every package when `names` is
/// empty.
pub fn update(root: &Path, names: &[String]) -> Result<Vec<String>, ReportedError> {
    edit(root, |_, text| {
        if names.is_empty() {
            return Ok((None, Update::All, None));
        }
        let packages = update_targets(text, names)?;
        Ok((None, Update::Packages(packages), None))
    })
}

/// A change to the root manifest, and the line announcing it.
struct Proposal {
    manifest: String,
    summary: String,
}

/// Under the project lock, reads the manifest, asks `propose` for the new
/// manifest (`None` keeps it) and what to drop from the lockfile, resolves
/// that, and replaces the lockfile and then the manifest.
fn edit(
    root: &Path,
    propose: impl FnOnce(&Path, &str) -> Result<(Option<String>, Update, Option<String>), String>,
) -> Result<Vec<String>, ReportedError> {
    let root = std::fs::canonicalize(root).map_err(|e| {
        fail(format!(
            "cannot open the project '{}': {}",
            root.display(),
            e
        ))
    })?;
    let _project = sync::lock_project(&root).map_err(fail)?;
    remove_stale_staging(&root);
    let manifest_path = root.join(MANIFEST_FILE);
    let before = read_manifest(&manifest_path).map_err(fail)?;
    let (manifest, update, summary) = propose(&root, &before).map_err(fail)?;
    let manifest = manifest.filter(|text| *text != before);
    let targets = match &update {
        Update::Packages(names) => names.clone(),
        _ => FxHashSet::default(),
    };
    let (old, new) = sync::resolve_proposal(&root, manifest.as_deref().unwrap_or(&before), update)?;
    if let Some(name) = unknown_target(&targets, old.as_ref(), &new) {
        return Err(fail(format!(
            "'{name}' is not a dependency of this project"
        )));
    }

    // A symlinked file is replaced through its link.
    let lock_path = lockfile::replaced_file(&root.join(LOCK_FILE));
    let manifest_path = lockfile::replaced_file(&manifest_path);
    let lock_changed = old
        .as_ref()
        .is_none_or(|old| !lockfile::equivalent(old, &new));
    let staged_lock = if lock_changed {
        let text = lockfile::encode(&lock_path, &new).map_err(fail)?;
        Some(lockfile::stage(&lock_path, &text).map_err(fail)?)
    } else {
        None
    };
    let staged_manifest = match &manifest {
        Some(text) => match lockfile::stage(&manifest_path, text) {
            Ok(staged) => Some(staged),
            Err(e) => {
                discard(staged_lock.as_deref());
                return Err(fail(e));
            }
        },
        None => None,
    };
    if let Some(staged) = &staged_lock
        && let Err(e) = std::fs::rename(staged, &lock_path)
    {
        discard(Some(staged));
        discard(staged_manifest.as_deref());
        return Err(fail(format!(
            "failed to replace '{}': {}",
            lock_path.display(),
            e
        )));
    }
    if let Some(staged) = &staged_manifest
        && let Err(e) = std::fs::rename(staged, &manifest_path)
    {
        discard(Some(staged));
        return Err(fail(format!(
            "updated '{}' but failed to replace '{}': {}; the next build resolves the lockfile again",
            lock_path.display(),
            manifest_path.display(),
            e
        )));
    }

    let mut lines: Vec<String> = summary.into_iter().collect();
    let mut changed = changes(old.as_ref(), &new);
    if changed.is_empty()
        && lock_changed
        && let Some(old) = &old
    {
        // The same copies, with dependencies moved between them.
        changed = sync::drift_edges(old, &new);
    }
    lines.extend(changed);
    Ok(lines)
}

/// The first of `targets` that neither lock holds: without a lock to check
/// them against beforehand, a name may be a typo. A target in the old lock
/// may be gone from the new one, when another target stopped requiring it.
fn unknown_target<'t>(
    targets: &'t FxHashSet<String>,
    old: Option<&LockFile>,
    new: &LockFile,
) -> Option<&'t String> {
    let in_lock = |lock: &LockFile, name: &str| lock.package.iter().any(|entry| entry.name == name);
    targets
        .iter()
        .filter(|name| !in_lock(new, name) && !old.is_some_and(|old| in_lock(old, name)))
        .min()
}

/// Reads a manifest, which must be a regular file: the project lock is held,
/// and reading a FIFO could wait forever.
fn read_manifest(path: &Path) -> Result<String, String> {
    DiskSources
        .read_text(path)
        .map(|text| text.text().to_string())
        .map_err(|e| format!("failed to read '{}': {}", path.display(), e))
}

/// Removes files a command staged in `root` but never renamed, because it
/// died first. Only the project lock's holder stages files there.
fn remove_stale_staging(root: &Path) {
    let Ok(entries) = std::fs::read_dir(root) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        // Exactly what `lockfile::stage` writes: `.<file>.<pid>.tmp`.
        let staged = [MANIFEST_FILE, LOCK_FILE].iter().any(|file| {
            name.strip_prefix(&format!(".{file}."))
                .and_then(|rest| rest.strip_suffix(".tmp"))
                .is_some_and(|pid| !pid.is_empty() && pid.bytes().all(|b| b.is_ascii_digit()))
        });
        if staged && entry.file_type().is_ok_and(|kind| kind.is_file()) {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

fn discard(staged: Option<&Path>) {
    if let Some(staged) = staged {
        let _ = std::fs::remove_file(staged);
    }
}

fn fail(message: String) -> ReportedError {
    eprintln!("error: {message}");
    ReportedError
}

fn parse_document(text: &str) -> Result<DocumentMut, String> {
    text.parse::<DocumentMut>()
        .map_err(|e| format!("failed to parse {MANIFEST_FILE}: {e}"))
}

/// The alias a `[require]` entry gives its package: `alias`, or else the last
/// segment of its name.
fn entry_alias(key: &str, item: &Item) -> Option<String> {
    let explicit = item
        .as_table_like()
        .and_then(|table| table.get("alias"))
        .and_then(Item::as_str);
    match explicit {
        Some(alias) => Some(alias.to_string()),
        None => normalize_module_path(key)
            .and_then(|name| get_package_name(&name))
            .ok()
            .map(|alias| alias.to_string()),
    }
}

/// The key of the `[require]` entry naming `name` (normalized).
fn required_key(require: &dyn TableLike, name: &str) -> Option<String> {
    require
        .iter()
        .find(|(key, _)| normalize_module_path(key).is_ok_and(|key| key == name))
        .map(|(key, _)| key.to_string())
}

fn propose_add(
    root: &Path,
    text: &str,
    addition: &Addition,
    newest: impl FnOnce(&str, &str) -> Result<Option<semver::Version>, String>,
) -> Result<Proposal, String> {
    // A requirement never holds `/` or `:`, which tells `name@1.2` from a
    // name spelled `git@host:owner/repo`.
    let (spec_name, requirement) = match addition.spec.as_deref() {
        Some(spec) => match spec.rsplit_once('@') {
            Some((name, requirement)) if !requirement.contains(['/', ':']) => {
                (Some(name), Some(requirement.trim()))
            }
            _ => (Some(spec), None),
        },
        None => (None, None),
    };
    let requirement = requirement
        .map(|requirement| {
            if requirement.is_empty() {
                return Err("a version requirement must follow `@`".to_string());
            }
            semver::VersionReq::parse(requirement)
                .map_err(|e| format!("`{requirement}` is not a version requirement: {e}"))
        })
        .transpose()?;
    let fixed = addition.tag.is_some() || addition.branch.is_some() || addition.commit.is_some();
    if requirement.is_some() && fixed {
        return Err(
            "a version requirement cannot be combined with --tag, --branch or --commit".into(),
        );
    }

    let name = match &addition.path {
        Some(dir) => {
            if requirement.is_some() {
                return Err("a path dependency takes no version requirement".into());
            }
            let manifest_path = root.join(dir).join(MANIFEST_FILE);
            let text = read_manifest(&manifest_path)?;
            let declared = read_declared(&text)
                .map_err(|e| format!("failed to parse '{}': {}", manifest_path.display(), e))?;
            let declared = declared
                .name
                .ok_or_else(|| format!("'{}' names no package", manifest_path.display()))?;
            let declared = normalize_module_path(&declared)?;
            if let Some(name) = spec_name
                && normalize_module_path(name)? != declared
            {
                return Err(format!(
                    "'{}' is the package '{}', not '{}'",
                    dir.display(),
                    declared,
                    name
                ));
            }
            declared
        }
        None => normalize_module_path(
            spec_name.ok_or("name the package to add, or give its directory with --path")?,
        )?,
    };

    let mut document = parse_document(text)?;
    let own_alias = document
        .get("package")
        .and_then(|package| package.get("name"))
        .and_then(Item::as_str)
        .and_then(|name| get_package_name(name).ok());
    if !document.contains_key("require") {
        document.insert("require", Item::Table(Table::new()));
    }
    let require = document["require"]
        .as_table_like_mut()
        .ok_or_else(|| format!("`require` in {MANIFEST_FILE} is not a table"))?;

    let existing = required_key(require, &name);
    if let Some(key) = &existing
        && !addition.force
    {
        return Err(format!(
            "'{name}' is already required (as `{key}`); use --force to replace it"
        ));
    }
    // A replaced requirement keeps its alias and Git URL unless new ones are
    // given: code and mirrors depend on them, not on the selector.
    let kept = |field: &str| {
        existing
            .as_deref()
            .and_then(|key| require.get(key))
            .and_then(Item::as_table_like)
            .and_then(|entry| entry.get(field))
            .and_then(Item::as_str)
            .map(str::to_string)
    };
    let kept_alias = kept("alias");
    let git = match (&addition.git, &addition.path) {
        (Some(git), _) => Some(git.trim().to_string()),
        (None, None) => kept("git").map(|git| git.trim().to_string()),
        (None, Some(_)) => None,
    };
    // Checked before any remote is contacted, as the manifest would be,
    // whether given or kept from the replaced requirement.
    if let Some(url) = &git {
        if url.is_empty() {
            return Err(format!("the Git URL for '{name}' is empty"));
        }
        check_transport(url).map_err(|e| format!("the Git URL for '{name}' {e}"))?;
    }

    let default = get_package_name(&name)?.to_string();
    let alias = match addition.alias.as_ref().or(kept_alias.as_ref()) {
        Some(alias) => {
            check_alias(alias)?;
            alias.clone()
        }
        None if check_alias(&default).is_ok() => default.clone(),
        None => {
            let derived = default.replace(['-', '.'], "_");
            check_alias(&derived).map_err(|_| {
                format!("'{name}' needs an alias: `{default}` is not a valid one; choose one with --alias")
            })?;
            derived
        }
    };
    if let Some((other, _)) = require.iter().find(|(key, item)| {
        Some(key.to_string()) != existing && entry_alias(key, item).as_deref() == Some(&alias)
    }) {
        return Err(format!(
            "the alias `{alias}` is already used by `{other}`; choose another with --alias"
        ));
    }
    if own_alias.as_deref() == Some(alias.as_str()) {
        return Err(format!(
            "the alias `{alias}` is this package's own name; choose another with --alias"
        ));
    }

    let requirement = if fixed || addition.path.is_some() {
        None
    } else if let Some(requirement) = requirement {
        Some(requirement)
    } else {
        let url = match &git {
            Some(url) => url.clone(),
            None => derive_git_url(&name)
                .ok_or_else(|| {
                    format!("cannot derive a Git URL for '{name}'; give one with --git")
                })?
                .to_string(),
        };
        let version = newest(&name, &url)?.ok_or_else(|| {
            format!(
                "'{name}' has no releases; give a requirement (`{name}@<requirement>`) or select a revision with --tag, --branch or --commit"
            )
        })?;
        Some(semver::VersionReq::parse(&format!("^{version}")).map_err(|e| e.to_string())?)
    };

    let (value, selected) = if addition.path.is_none()
        && git.is_none()
        && !fixed
        && alias == default
        && let Some(requirement) = &requirement
    {
        (
            Value::from(requirement.to_string()),
            requirement.to_string(),
        )
    } else {
        let mut table = InlineTable::new();
        let mut selected = Vec::new();
        if let Some(path) = &addition.path {
            // Written as given: a lossy spelling could name another directory.
            let path = path
                .to_str()
                .ok_or_else(|| format!("'{}' is not valid UTF-8", path.display()))?
                .to_string();
            selected.push(format!("path {path}"));
            table.insert("path", path.into());
        }
        if let Some(git) = &git {
            table.insert("git", git.as_str().into());
        }
        if let Some(requirement) = &requirement {
            selected.push(requirement.to_string());
            table.insert("version", requirement.to_string().into());
        }
        for (field, value) in [
            ("tag", &addition.tag),
            ("branch", &addition.branch),
            ("commit", &addition.commit),
        ] {
            if let Some(value) = value {
                selected.push(format!("{field} {value}"));
                table.insert(field, value.as_str().into());
            }
        }
        if selected.is_empty() {
            selected.push("default branch".into());
        }
        if alias != default {
            selected.push(format!("as {alias}"));
            table.insert("alias", alias.as_str().into());
        }
        (Value::InlineTable(table), selected.join(", "))
    };

    let verb = match existing.as_deref().and_then(|key| require.get_mut(key)) {
        Some(Item::Table(table)) => {
            // `[require."name"]`: its fields are replaced, keeping the table
            // where it is, with its header and comments.
            let fields: Vec<(String, Value)> = match value {
                Value::InlineTable(fields) => fields
                    .into_iter()
                    .map(|(k, v)| (k.to_string(), v))
                    .collect(),
                value => vec![("version".to_string(), value)],
            };
            for field in ["version", "tag", "branch", "commit", "path", "git", "alias"] {
                let new = fields
                    .iter()
                    .find(|(name, _)| name == field)
                    .map(|(_, value)| value);
                match (table.get_mut(field), new) {
                    // Unchanged fields stay as written, comments and all.
                    (Some(old), Some(new)) if old.as_str() == new.as_str() => {}
                    (Some(Item::Value(old)), Some(new)) => {
                        let decor = old.decor().clone();
                        *old = new.clone();
                        *old.decor_mut() = decor;
                    }
                    (_, Some(new)) => {
                        table.insert(field, Item::Value(new.clone()));
                    }
                    (_, None) => {
                        table.remove(field);
                    }
                }
            }
            "Replaced"
        }
        Some(item) => {
            // Keeps the key, and the comments and spacing around the value.
            let mut value = value;
            if let Some(old) = item.as_value() {
                *value.decor_mut() = old.decor().clone();
            }
            *item = Item::Value(value);
            "Replaced"
        }
        None => {
            require.insert(&name, Item::Value(value));
            "Added"
        }
    };
    Ok(Proposal {
        manifest: document.to_string(),
        summary: format!("{verb} {name} ({selected})"),
    })
}

fn propose_remove(text: &str, target: &str) -> Result<Proposal, String> {
    let mut document = parse_document(text)?;
    let require = document
        .get_mut("require")
        .and_then(Item::as_table_like_mut);
    let key = require.as_deref().and_then(|require| {
        normalize_module_path(target)
            .ok()
            .and_then(|name| required_key(require, &name))
            .or_else(|| {
                require
                    .iter()
                    .find(|(key, item)| entry_alias(key, item).as_deref() == Some(target))
                    .map(|(key, _)| key.to_string())
            })
    });
    let (Some(require), Some(key)) = (require, key) else {
        return Err(format!("'{target}' is not a dependency in {MANIFEST_FILE}"));
    };
    require.remove(&key);
    if require.is_empty() {
        document.remove("require");
    }
    let name = normalize_module_path(&key).unwrap_or(key);
    Ok(Proposal {
        manifest: document.to_string(),
        summary: format!("Removed {name}"),
    })
}

/// The packages `taro update <names>` resolves again: each name is a package
/// name or a root dependency's alias. Whether the project depends on them is
/// checked after resolution ([`unknown_target`]), which may add them.
fn update_targets(text: &str, names: &[String]) -> Result<FxHashSet<String>, String> {
    let document = parse_document(text)?;
    let require = document.get("require").and_then(Item::as_table_like);
    let mut packages = FxHashSet::default();
    for target in names {
        let by_alias = require.and_then(|require| {
            require
                .iter()
                .find(|(key, item)| entry_alias(key, item).as_deref() == Some(target))
                .and_then(|(key, _)| normalize_module_path(key).ok())
        });
        let name = match by_alias {
            Some(name) => name,
            None => normalize_module_path(target).map_err(|_| {
                format!("'{target}' is neither a package name nor a dependency alias")
            })?,
        };
        packages.insert(name);
    }
    Ok(packages)
}

/// How a change line shows a lock entry: its version, else its revision, else
/// its path.
fn label(entry: &LockPackage) -> String {
    if let Some(version) = &entry.version {
        return version.clone();
    }
    if let Some(revision) = &entry.revision {
        return revision.chars().take(7).collect();
    }
    entry
        .path
        .as_deref()
        .map_or_else(|| "?".into(), |path| format!("path {path}"))
}

fn line(entry: &LockPackage) -> Line {
    Line::of_optional(
        entry
            .version
            .as_deref()
            .and_then(|version| semver::Version::parse(version).ok())
            .as_ref(),
    )
}

/// What changed between two lockfiles, one line per copy:
/// `name 1.6.0 -> 1.9.2`, `+ name 0.3.1` or `- name 1.0.0`.
fn changes(old: Option<&LockFile>, new: &LockFile) -> Vec<String> {
    let mut by_name = BTreeMap::<&str, (Vec<&LockPackage>, Vec<&LockPackage>)>::new();
    for entry in old.iter().flat_map(|lock| &lock.package) {
        by_name.entry(&entry.name).or_default().0.push(entry);
    }
    for entry in &new.package {
        by_name.entry(&entry.name).or_default().1.push(entry);
    }
    let changed = |a: &LockPackage, b: &LockPackage| {
        a.node != b.node || a.version != b.version || a.source_type != b.source_type
    };
    let moved = |name: &str, a: &LockPackage, b: &LockPackage| {
        let (from, to) = (label(a), label(b));
        if from == to {
            // The same version from another revision, such as a moved branch.
            let revision = |entry: &LockPackage| {
                entry
                    .revision
                    .as_deref()
                    .map_or_else(|| "path".into(), |r| r.chars().take(7).collect::<String>())
            };
            format!("{name} {from} ({}) -> {to} ({})", revision(a), revision(b))
        } else {
            format!("{name} {from} -> {to}")
        }
    };
    let mut lines = Vec::new();
    for (name, (mut before, mut after)) in by_name {
        before.sort_by_key(|entry| line(entry));
        after.sort_by_key(|entry| line(entry));
        if let ([a], [b]) = (before.as_slice(), after.as_slice()) {
            if changed(a, b) {
                lines.push(moved(name, a, b));
            }
            continue;
        }
        let mut added: Vec<&LockPackage> = Vec::new();
        for b in &after {
            match before.iter().position(|a| line(a) == line(b)) {
                Some(index) => {
                    let a = before.remove(index);
                    if changed(a, b) {
                        lines.push(moved(name, a, b));
                    }
                }
                None => added.push(b),
            }
        }
        lines.extend(before.iter().map(|a| format!("- {name} {}", label(a))));
        lines.extend(added.iter().map(|b| format!("+ {name} {}", label(b))));
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::{Addition, changes, propose_add, propose_remove};
    use crate::package::lockfile::{LockFile, LockPackage, LockSourceType};
    use crate::test_support::TempDir;
    use compiler::compile::config::PackageKind;
    use std::path::Path;

    const ROOT: &str = "# The app.\n[package]\nname = \"github.com/acme/app\"\n\n[require]\n# Parsing.\n\"github.com/acme/parser\" = \"^1.0\" # pinned\n";

    fn add(text: &str, addition: Addition) -> Result<(String, String), String> {
        propose_add(Path::new("/nowhere"), text, &addition, |_, _| {
            Ok(Some(semver::Version::new(1, 4, 0)))
        })
        .map(|proposal| (proposal.manifest, proposal.summary))
    }

    fn spec(spec: &str) -> Addition {
        Addition {
            spec: Some(spec.into()),
            ..Default::default()
        }
    }

    #[test]
    fn additions_keep_the_rest_of_the_manifest() {
        let (manifest, summary) = add(ROOT, spec("github.com/acme/http")).unwrap();
        assert_eq!(
            manifest,
            format!("{ROOT}\"github.com/acme/http\" = \"^1.4.0\"\n")
        );
        assert_eq!(summary, "Added github.com/acme/http (^1.4.0)");
    }

    #[test]
    fn requirements_are_caret_requirements_by_default() {
        let (manifest, _) = add(ROOT, spec("github.com/acme/http@1.2")).unwrap();
        assert!(
            manifest.contains("\"github.com/acme/http\" = \"^1.2\""),
            "{manifest}"
        );
        let (manifest, _) = add(ROOT, spec("github.com/acme/http@>=1.2, <3")).unwrap();
        assert!(manifest.contains("\">=1.2, <3\""), "{manifest}");
        assert!(add(ROOT, spec("github.com/acme/http@")).is_err());
        assert!(add(ROOT, spec("github.com/acme/http@one")).is_err());
        let (manifest, _) = add(ROOT, spec("git@github.com:acme/http")).unwrap();
        assert!(
            manifest.contains("\"github.com/acme/http\" = \"^1.4.0\""),
            "{manifest}"
        );
    }

    #[test]
    fn a_manifest_without_requirements_gains_a_require_table() {
        let root = "[package]\nname = \"github.com/acme/app\"\n";
        let (manifest, _) = add(root, spec("github.com/acme/http")).unwrap();
        assert_eq!(
            manifest,
            format!("{root}\n[require]\n\"github.com/acme/http\" = \"^1.4.0\"\n")
        );
    }

    #[test]
    fn aliases_default_to_the_last_segment_or_one_derived_from_it() {
        let (manifest, summary) = add(ROOT, spec("github.com/acme/is-even")).unwrap();
        assert!(
            manifest.contains(
                "\"github.com/acme/is-even\" = { version = \"^1.4.0\", alias = \"is_even\" }"
            ),
            "{manifest}"
        );
        assert_eq!(
            summary,
            "Added github.com/acme/is-even (^1.4.0, as is_even)"
        );
        let error = add(ROOT, spec("github.com/acme/func")).unwrap_err();
        assert!(error.contains("--alias"), "{error}");
        let (manifest, _) = add(
            ROOT,
            Addition {
                alias: Some("functions".into()),
                ..spec("github.com/acme/func")
            },
        )
        .unwrap();
        assert!(manifest.contains("alias = \"functions\""), "{manifest}");
        assert!(
            add(
                ROOT,
                Addition {
                    alias: Some("std".into()),
                    ..spec("github.com/acme/x")
                }
            )
            .is_err()
        );
    }

    #[test]
    fn aliases_already_in_use_ask_for_another() {
        let error = add(ROOT, spec("github.com/other/parser")).unwrap_err();
        assert!(
            error.contains("`parser` is already used by `github.com/acme/parser`"),
            "{error}"
        );
        let error = add(ROOT, spec("github.com/other/app")).unwrap_err();
        assert!(error.contains("own name"), "{error}");
    }

    #[test]
    fn required_packages_are_replaced_only_with_force() {
        let error = add(ROOT, spec("https://github.com/acme/parser.git@2")).unwrap_err();
        assert!(error.contains("already required"), "{error}");
        let (manifest, summary) = add(
            ROOT,
            Addition {
                force: true,
                ..spec("github.com/acme/parser@2")
            },
        )
        .unwrap();
        assert!(
            manifest.contains("# Parsing.\n\"github.com/acme/parser\" = \"^2\" # pinned\n"),
            "{manifest}"
        );
        assert_eq!(summary, "Replaced github.com/acme/parser (^2)");
    }

    #[test]
    fn fixed_selectors_and_sources_are_written_in_full() {
        let (manifest, summary) = add(
            ROOT,
            Addition {
                git: Some("git@example.com:acme/http.git".into()),
                branch: Some("main".into()),
                ..spec("github.com/acme/http")
            },
        )
        .unwrap();
        assert!(
            manifest.contains(
                "\"github.com/acme/http\" = { git = \"git@example.com:acme/http.git\", branch = \"main\" }"
            ),
            "{manifest}"
        );
        assert_eq!(summary, "Added github.com/acme/http (branch main)");
        let error = add(
            ROOT,
            Addition {
                tag: Some("v1.0.0".into()),
                ..spec("github.com/acme/http@1")
            },
        )
        .unwrap_err();
        assert!(error.contains("cannot be combined"), "{error}");
    }

    #[test]
    fn releases_are_needed_without_a_requirement() {
        let error = propose_add(
            Path::new("/"),
            ROOT,
            &spec("github.com/acme/http"),
            |_, _| Ok(None),
        )
        .err()
        .unwrap();
        assert!(error.contains("has no releases"), "{error}");
    }

    #[test]
    fn path_dependencies_are_named_by_their_manifest() {
        let workspace = TempDir::new("deps-path");
        let lib = workspace.join("lib");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::write(
            lib.join("package.toml"),
            "[package]\nname = \"github.com/acme/lib\"\nversion = \"1.0.0\"\n",
        )
        .unwrap();
        let addition = Addition {
            path: Some("lib".into()),
            ..Default::default()
        };
        let proposal = propose_add(&workspace, ROOT, &addition, |_, _| {
            panic!("path dependencies need no release")
        })
        .ok()
        .unwrap();
        assert!(
            proposal
                .manifest
                .contains("\"github.com/acme/lib\" = { path = \"lib\" }"),
            "{}",
            proposal.manifest
        );
        let mismatch = Addition {
            spec: Some("github.com/acme/other".into()),
            ..addition
        };
        let error = propose_add(&workspace, ROOT, &mismatch, |_, _| Ok(None))
            .err()
            .unwrap();
        assert!(
            error.contains("is the package 'github.com/acme/lib'"),
            "{error}"
        );
    }

    #[test]
    fn removals_find_dependencies_by_name_or_alias() {
        let text = format!(
            "{ROOT}\"github.com/acme/is-even\" = {{ version = \"^1\", alias = \"even\" }}\n"
        );
        for target in [
            "github.com/acme/parser",
            "parser",
            "https://github.com/acme/parser",
        ] {
            let proposal = propose_remove(&text, target).ok().unwrap();
            assert!(
                !proposal.manifest.contains("acme/parser"),
                "{}",
                proposal.manifest
            );
            assert_eq!(proposal.summary, "Removed github.com/acme/parser");
        }
        let proposal = propose_remove(&text, "even").ok().unwrap();
        assert!(!proposal.manifest.contains("is-even"));
        assert!(propose_remove(&text, "is-even").is_err());
        assert!(propose_remove("[package]\nname = \"github.com/acme/app\"\n", "x").is_err());
        let last = propose_remove(ROOT, "parser").ok().unwrap();
        assert_eq!(
            last.manifest,
            "# The app.\n[package]\nname = \"github.com/acme/app\"\n"
        );
    }

    fn entry(name: &str, version: &str, revision: &str) -> LockPackage {
        LockPackage {
            node: format!("{name}@{revision}"),
            name: name.into(),
            kind: PackageKind::Library,
            no_std_prelude: false,
            source_type: LockSourceType::Index,
            url: Some(format!("https://{name}.git")),
            path: None,
            requests: Vec::new(),
            revision: Some(revision.into()),
            tag: None,
            version: Some(version.into()).filter(|version: &String| !version.is_empty()),
            tree_hash: None,
            deps: Default::default(),
        }
    }

    fn lock(entries: Vec<LockPackage>) -> LockFile {
        LockFile {
            package: entries,
            ..LockFile::new()
        }
    }

    #[test]
    fn changes_name_each_copy() {
        let old = lock(vec![
            entry("http", "1.6.0", "a1"),
            entry("old", "1.0.0", "b1"),
            entry("json", "1.0.0", "c1"),
            entry("json", "2.0.0", "c2"),
            entry("tip", "", "d1111111111"),
            entry("same", "1.0.0", "e1"),
        ]);
        let new = lock(vec![
            entry("http", "1.9.2", "a2"),
            entry("io", "0.3.1", "f1"),
            entry("json", "2.1.0", "c3"),
            entry("json", "3.0.0", "c4"),
            entry("tip", "", "d2222222222"),
            entry("same", "1.0.0", "e1"),
        ]);
        assert_eq!(
            changes(Some(&old), &new),
            [
                "http 1.6.0 -> 1.9.2",
                "+ io 0.3.1",
                "json 2.0.0 -> 2.1.0",
                "- json 1.0.0",
                "+ json 3.0.0",
                "- old 1.0.0",
                "tip d111111 -> d222222",
            ]
        );
        assert_eq!(changes(None, &new).len(), 6);
    }

    #[test]
    fn git_urls_are_checked_before_any_remote_is_contacted() {
        let error = propose_add(
            Path::new("/"),
            ROOT,
            &Addition {
                git: Some("https://user:token@example.com/acme/http.git".into()),
                ..spec("github.com/acme/http")
            },
            |_, _| panic!("the remote must not be contacted"),
        )
        .err()
        .unwrap();
        assert!(error.contains("password or token"), "{error}");
        // A URL kept from the replaced requirement is checked too.
        let text = format!(
            "{ROOT}\"github.com/acme/http\" = {{ version = \"^1\", git = \"https://user:token@example.com/acme/http.git\" }}\n"
        );
        let error = propose_add(
            Path::new("/"),
            &text,
            &Addition {
                force: true,
                ..spec("github.com/acme/http")
            },
            |_, _| panic!("the remote must not be contacted"),
        )
        .err()
        .unwrap();
        assert!(error.contains("password or token"), "{error}");
    }

    #[test]
    fn forced_replacements_keep_the_alias_and_git_url() {
        let text = format!(
            "{ROOT}\"github.com/acme/http\" = {{ version = \"^1\", alias = \"web\", git = \"ssh://mirror/acme/http\" }}\n"
        );
        let (manifest, _) = add(
            &text,
            Addition {
                force: true,
                ..spec("github.com/acme/http@2")
            },
        )
        .unwrap();
        assert!(
            manifest.contains("\"github.com/acme/http\" = { git = \"ssh://mirror/acme/http\", version = \"^2\", alias = \"web\" }"),
            "{manifest}"
        );
    }

    #[test]
    fn table_requirements_are_edited_in_place() {
        let text = format!(
            "{ROOT}\n# The web stack.\n[require.\"github.com/acme/http\"]\nversion = \"^1\" # old\nalias = \"web\" # public import name\n\n[other]\nx = 1\n"
        );
        let (manifest, _) = add(
            &text,
            Addition {
                force: true,
                ..spec("github.com/acme/http@2")
            },
        )
        .unwrap();
        assert!(
            manifest.contains("# The web stack.\n[require.\"github.com/acme/http\"]\nversion = \"^2\" # old\nalias = \"web\" # public import name\n\n[other]"),
            "{manifest}"
        );
        let removed = propose_remove(&manifest, "web").ok().unwrap();
        assert!(
            !removed.manifest.contains("acme/http"),
            "{}",
            removed.manifest
        );
        assert!(
            removed.manifest.contains("[other]\nx = 1"),
            "{}",
            removed.manifest
        );
    }

    #[cfg(unix)]
    #[test]
    fn manifests_that_are_not_regular_files_are_refused() {
        let workspace = TempDir::new("deps-fifo");
        let fifo = workspace.join("package.toml");
        let made = std::process::Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .expect("mkfifo");
        assert!(made.success());
        // Opening a FIFO for reading would wait for a writer forever.
        assert!(super::read_manifest(&fifo).is_err());
        assert!(crate::package::lockfile::read_text(&fifo).is_err());
    }

    #[test]
    fn additions_beside_table_requirements_stay_in_the_require_table() {
        let text = "[package]\nname = \"github.com/acme/app\"\n\n[require.\"github.com/acme/web\"]\nversion = \"^1\"\n";
        let (manifest, _) = add(text, spec("github.com/acme/http")).unwrap();
        let parsed: toml::Table = toml::from_str(&manifest).expect(&manifest);
        let require = parsed["require"].as_table().expect("require");
        assert_eq!(
            require["github.com/acme/http"].as_str(),
            Some("^1.4.0"),
            "{manifest}"
        );
        assert!(require["github.com/acme/web"].is_table(), "{manifest}");
    }

    #[test]
    fn update_targets_may_leave_the_lock_but_must_have_been_in_one() {
        let old = lock(vec![entry("a", "1.0.0", "a1"), entry("b", "1.0.0", "b1")]);
        let new = lock(vec![entry("a", "1.1.0", "a2")]);
        let targets = |names: &[&str]| -> rustc_hash::FxHashSet<String> {
            names.iter().map(|name| name.to_string()).collect()
        };
        // `a 1.1` stopped requiring `b`, which both were updated.
        assert_eq!(
            super::unknown_target(&targets(&["a", "b"]), Some(&old), &new),
            None
        );
        assert_eq!(
            super::unknown_target(&targets(&["a", "typo"]), Some(&old), &new).map(String::as_str),
            Some("typo")
        );
        assert_eq!(
            super::unknown_target(&targets(&["b"]), None, &new).map(String::as_str),
            Some("b")
        );
    }

    #[cfg(unix)]
    #[test]
    fn path_dependencies_must_be_spelled_losslessly() {
        use std::os::unix::ffi::OsStrExt;
        let workspace = TempDir::new("deps-lossy");
        let dir = std::path::PathBuf::from(std::ffi::OsStr::from_bytes(b"lib\xff"));
        let lib = workspace.join(&dir);
        if std::fs::create_dir_all(&lib).is_err() {
            return; // The filesystem itself refuses such names (as APFS does).
        }
        std::fs::write(
            lib.join("package.toml"),
            "[package]\nname = \"github.com/acme/lib\"\n",
        )
        .unwrap();
        let addition = Addition {
            path: Some(dir),
            ..Default::default()
        };
        let error = propose_add(&workspace, ROOT, &addition, |_, _| Ok(None))
            .err()
            .unwrap();
        assert!(error.contains("not valid UTF-8"), "{error}");
    }

    #[cfg(unix)]
    #[test]
    fn staged_replacements_are_never_wider_than_the_file_they_replace() {
        use std::os::unix::fs::PermissionsExt;
        let workspace = TempDir::new("deps-stage-mode");
        let file = workspace.join("package.toml");
        std::fs::write(&file, "old").unwrap();
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o600)).unwrap();
        // A staging file a dead process with this ID left behind is replaced.
        let stale = workspace.join(format!(".package.toml.{}.tmp", std::process::id()));
        std::fs::write(&stale, "stale").unwrap();
        std::fs::set_permissions(&stale, std::fs::Permissions::from_mode(0o644)).unwrap();
        let staged = crate::package::lockfile::stage(&file, "new").unwrap();
        assert_eq!(staged, stale);
        let mode = std::fs::metadata(&staged).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(std::fs::read_to_string(&staged).unwrap(), "new");
    }

    #[cfg(unix)]
    #[test]
    fn staging_names_keep_every_byte_of_the_file_name() {
        use std::os::unix::ffi::OsStrExt;
        let workspace = TempDir::new("deps-stage-bytes");
        let a = workspace.join(std::ffi::OsStr::from_bytes(b"pkg\xfe"));
        let b = workspace.join(std::ffi::OsStr::from_bytes(b"pkg\xff"));
        if std::fs::write(&a, "a").is_err() || std::fs::write(&b, "b").is_err() {
            return; // The filesystem refuses such names (as APFS does).
        }
        let staged_a = crate::package::lockfile::stage(&a, "new a").unwrap();
        let staged_b = crate::package::lockfile::stage(&b, "new b").unwrap();
        assert_ne!(staged_a, staged_b);
        assert_eq!(std::fs::read_to_string(&staged_a).unwrap(), "new a");
    }
}
