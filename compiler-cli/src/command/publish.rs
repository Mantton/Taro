//! `taro publish`: checks a release locally, then asks the package index's
//! sync bot to index it by opening a sync issue on the index repository
//! (`docs/design/package-index.md` section 5).

use crate::{PublishArgs, package::index};
use compiler::{
    compile::source::DiskSources,
    constants::MANIFEST_FILE,
    error::{CompileResult, ReportedError},
    package::{
        manifest::Manifest,
        toolchain,
        utils::{cache_home, normalize_module_path},
    },
};
use git2::{Oid, Repository};
use std::path::Path;
use taro_package::{
    git,
    sync::{check_name, dependency_published, missing_taro},
    tree,
};

pub fn run(arguments: PublishArgs) -> CompileResult<()> {
    let fail = |message: String| {
        eprintln!("error: {message}");
        ReportedError
    };
    let root = std::env::current_dir()
        .map_err(|e| fail(format!("cannot read the current directory: {e}")))?;
    let name = package_name(&root).map_err(fail)?;
    let release = if arguments.sync {
        None
    } else {
        let url = format!("https://{name}.git");
        // One index snapshot for both checks, so they agree.
        let index = refreshed_index().map_err(fail)?;
        let release = check_release(&root, &name, &url, |deps, taro| {
            published_in(&index, deps, taro)
        })
        .map_err(fail)?;
        resolve_release(&root, &release, index).map_err(fail)?;
        Some(release)
    };
    let index_repo = index_repository(&index::url()).map_err(fail)?;

    let title = format!("sync: {name}");
    let body = match &release {
        Some(release) => format!(
            "Please index `{name}` {} (tag `{}`, commit `{}`).\n\nRequested with `taro publish`.",
            release.version, release.tag, release.commit
        ),
        None => format!("Please sync `{name}`.\n\nRequested with `taro publish --sync`."),
    };
    if let Some(release) = &release {
        println!(
            "Checked {name} {} (tag `{}`, tree {})",
            release.version, release.tag, release.tree_hash
        );
    }

    let opened = std::process::Command::new("gh")
        .args([
            "issue",
            "create",
            "--repo",
            &index_repo,
            "--title",
            &title,
            "--body",
            &body,
        ])
        .status();
    match opened {
        Ok(status) if status.success() => {
            println!(
                "The sync bot checks the release against its tags and adds it to the index; follow the issue above."
            );
        }
        _ => {
            println!(
                "Open this link to request the sync (with the GitHub CLI, `gh`, taro opens it for you):\n{}",
                new_issue_url(&index_repo, &title, &body)
            );
        }
    }
    Ok(())
}

/// The package's name, which must be indexable.
fn package_name(root: &Path) -> Result<String, String> {
    let manifest = Manifest::parse(&root.join(MANIFEST_FILE), &DiskSources)
        .map_err(|e| format!("{e}; run taro publish in a package's root directory"))?;
    let name = normalize_module_path(&manifest.package.name)?;
    check_name(&name)?;
    Ok(name)
}

#[derive(Debug)]
pub struct Release {
    pub version: semver::Version,
    pub tag: String,
    pub commit: git2::Oid,
    pub tree_hash: String,
}

/// The package index, freshly refreshed.
fn refreshed_index() -> Result<index::Index, String> {
    // Refreshing the shared index copy needs the cache lock, as resolution does.
    let _lock = crate::package::sync::lock_package_cache()?;
    index::Index::refresh(&index::url())
}

/// Removes a directory when dropped.
struct Scratch(std::path::PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Resolves the release as a fresh consumer on this Taro would: from the
/// tagged commit's manifest against `index`, without this checkout's
/// lockfile or local changes. `describe` has already checked the tree and
/// that every dependency is a plain version requirement, so only the
/// manifest is needed.
pub(crate) fn resolve_release(
    root: &Path,
    release: &Release,
    index: index::Index,
) -> Result<(), String> {
    let repo = Repository::discover(root)
        .map_err(|e| format!("'{}' is not in a Git repository: {e}", root.display()))?;
    let manifest = tree::read_text(&repo, release.commit, MANIFEST_FILE)?
        .ok_or_else(|| format!("`{}` has no {MANIFEST_FILE}", release.tag))?;
    let scratch = Scratch(
        cache_home()?
            .join("publish")
            .join(format!("{}-{}", release.commit, std::process::id())),
    );
    if scratch.0.exists() {
        std::fs::remove_dir_all(&scratch.0)
            .map_err(|e| format!("cannot remove '{}': {e}", scratch.0.display()))?;
    }
    std::fs::create_dir_all(&scratch.0)
        .map_err(|e| format!("cannot create '{}': {e}", scratch.0.display()))?;
    std::fs::write(scratch.0.join(MANIFEST_FILE), manifest)
        .map_err(|e| format!("cannot write '{}': {e}", scratch.0.display()))?;
    crate::package::sync::resolve_fresh(scratch.0.clone(), index)
        .map(|_| ())
        .map_err(|_| {
            format!(
                "`{}` does not resolve for a fresh consumer on this Taro; fix the error above before publishing",
                release.tag
            )
        })
}

/// Checks `deps` against `index`, as the sync bot will.
fn published_in(
    index: &index::Index,
    deps: &[index::Dependency],
    taro: &semver::Version,
) -> Result<(), String> {
    for dep in deps {
        check_name(&dep.name).map_err(|e| format!("its dependency {e}"))?;
        match index.versions(&dep.name)? {
            Some(listing) => dependency_published(&listing, dep, taro)?,
            None => {
                return Err(format!(
                    "its dependency '{}' is not in the index; publish it first",
                    dep.name
                ));
            }
        }
    }
    Ok(())
}

/// Checks the release of the version in `root`'s manifest: its tag exists,
/// passes the checks the sync bot applies (`deps_published` checks the
/// dependencies against the index), and is on `remote` at the same commit.
pub fn check_release(
    root: &Path,
    name: &str,
    remote: &str,
    deps_published: impl Fn(&[index::Dependency], &semver::Version) -> Result<(), String>,
) -> Result<Release, String> {
    let manifest = Manifest::parse(&root.join(MANIFEST_FILE), &DiskSources)?;
    let version = manifest.package.version.clone().ok_or_else(|| {
        format!("{MANIFEST_FILE} has no `version`; add one, such as `version = \"0.1.0\"`")
    })?;
    let repo = Repository::discover(root)
        .map_err(|e| format!("'{}' is not in a Git repository: {e}", root.display()))?;
    let at_root = repo
        .workdir()
        .is_some_and(|workdir| workdir.canonicalize().ok() == root.canonicalize().ok());
    if !at_root {
        return Err("a published package must be at the root of its repository".to_string());
    }
    // Both spellings name the version; the bot refuses it if they disagree.
    let spellings = [format!("v{version}"), version.to_string()];
    let local: Vec<(&String, Oid)> = spellings
        .iter()
        .filter_map(|tag| {
            let commit = repo
                .find_reference(&format!("refs/tags/{tag}"))
                .and_then(|reference| reference.peel_to_commit())
                .ok()?;
            Some((tag, commit.id()))
        })
        .collect();
    let Some(&(tag, _)) = local.first() else {
        return Err(format!(
            "there is no tag for version {version}; tag the release and push it: `git tag v{version} && git push origin v{version}`"
        ));
    };
    let tag = tag.clone();
    if local.iter().any(|(_, commit)| *commit != local[0].1) {
        return Err(format!(
            "`{}` and `{}` point at different commits; delete one so the version names one release",
            spellings[0], spellings[1]
        ));
    }
    let entry = index::describe(&repo, name, &tag)?;
    let commit = entry.revision()?;
    let taro = entry
        .taro()?
        .ok_or_else(|| {
            format!(
                "`{tag}` cannot be published: {}",
                missing_taro(Some(&toolchain::for_new_package()))
            )
        })?;
    toolchain::check(name, Some(&taro))?;
    deps_published(&entry.deps, &taro)?;
    let refs = git::list_remote(&repo, remote)?;
    for other in &spellings {
        if let Some(pushed) = refs.tags.get(other)
            && *pushed != commit
        {
            return Err(format!(
                "`{other}` is {pushed} on {remote} but this release is {commit}; the version must name one commit"
            ));
        }
    }
    match refs.tags.get(&tag) {
        Some(_) => {}
        None => {
            return Err(format!(
                "`{tag}` is not on {remote} yet; push it first: `git push origin {tag}`"
            ));
        }
    }
    Ok(Release {
        version,
        tag,
        commit,
        tree_hash: entry.tree_hash,
    })
}

/// `owner/repo` of the GitHub repository holding the index at `url`.
fn index_repository(url: &str) -> Result<String, String> {
    let name = |part: &str| {
        !part.is_empty()
            && part != "."
            && part != ".."
            && part.chars().all(|c| c.is_ascii_alphanumeric() || "._-".contains(c))
    };
    let path = url
        .strip_prefix("https://github.com/")
        .map(|path| path.trim_end_matches('/'))
        .map(|path| path.strip_suffix(".git").unwrap_or(path))
        .filter(|path| path.split_once('/').is_some_and(|(owner, repo)| name(owner) && name(repo)));
    path.map(str::to_string).ok_or_else(|| {
        format!(
            "publishing needs a package index on GitHub, but {} is '{}'",
            index::URL_VARIABLE,
            git::redact(url)
        )
    })
}

/// A link to GitHub's new-issue page with the title and body filled in.
fn new_issue_url(repo: &str, title: &str, body: &str) -> String {
    let encode = |text: &str| {
        let mut out = String::new();
        for byte in text.bytes() {
            if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.' | b'~') {
                out.push(byte as char);
            } else {
                out.push_str(&format!("%{byte:02X}"));
            }
        }
        out
    };
    format!(
        "https://github.com/{repo}/issues/new?title={}&body={}",
        encode(title),
        encode(body)
    )
}

#[cfg(test)]
mod tests {
    use super::{check_release, index_repository, new_issue_url, package_name};
    use crate::test_support::TempDir;
    use git2::{Repository, Signature};
    use std::path::Path;

    const NAME: &str = "github.com/example/dep";

    fn commit(repo: &Repository, dir: &Path, manifest: &str) -> git2::Oid {
        std::fs::write(dir.join("package.toml"), manifest).unwrap();
        let mut index = repo.index().unwrap();
        index.add_path(Path::new("package.toml")).unwrap();
        index.write().unwrap();
        let tree = repo.find_tree(index.write_tree().unwrap()).unwrap();
        let signature = Signature::now("Taro Test", "taro@example.com").unwrap();
        let parents: Vec<_> = repo
            .head()
            .ok()
            .map(|head| head.peel_to_commit().unwrap())
            .into_iter()
            .collect();
        let parents: Vec<_> = parents.iter().collect();
        repo.commit(
            Some("HEAD"),
            &signature,
            &signature,
            "release",
            &tree,
            &parents,
        )
        .unwrap()
    }

    fn tag(repo: &Repository, name: &str, commit: git2::Oid) {
        let object = repo.find_object(commit, None).unwrap();
        repo.tag_lightweight(name, &object, true).unwrap();
    }

    /// A package at `local` and a bare "remote" it was cloned from.
    fn setup(label: &str) -> (TempDir, std::path::PathBuf, Repository, String) {
        let workspace = TempDir::new(label);
        let local = workspace.join("local");
        std::fs::create_dir_all(&local).unwrap();
        let repo = Repository::init(&local).unwrap();
        let remote = workspace.join("remote.git");
        Repository::init_bare(&remote).unwrap();
        let remote = remote.to_str().unwrap().to_string();
        (workspace, local, repo, remote)
    }

    fn push(repo: &Repository, remote: &str, refspec: &str) {
        repo.remote_anonymous(remote)
            .unwrap()
            .push(&[refspec], None)
            .unwrap();
    }

    fn no_deps(_: &[crate::package::index::Dependency], _: &semver::Version) -> Result<(), String> {
        Ok(())
    }

    const MANIFEST: &str = "[package]\nname = \"github.com/example/dep\"\nversion = \"1.2.0\"\ntaro = \"0.1.0\"\nkind = \"library\"\n";

    #[test]
    fn releases_must_be_tagged_and_pushed() {
        let (_workspace, local, repo, remote) = setup("publish-release");
        let first = commit(&repo, &local, MANIFEST);
        let missing = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(
            missing.contains("there is no tag for version 1.2.0"),
            "{missing}"
        );

        tag(&repo, "v1.2.0", first);
        let unpushed = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(unpushed.contains("is not on"), "{unpushed}");

        push(&repo, &remote, "refs/tags/v1.2.0");
        let release = check_release(&local, NAME, &remote, no_deps).unwrap();
        assert_eq!((release.tag.as_str(), release.commit), ("v1.2.0", first));
        assert!(release.tree_hash.starts_with("tree1:"));

        let second = commit(&repo, &local, &format!("{MANIFEST}# changed\n"));
        tag(&repo, "v1.2.0", second);
        let moved = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(
            moved.contains("must name one commit"),
            "{moved}"
        );
    }

    #[test]
    fn both_tag_spellings_must_agree() {
        let (_workspace, local, repo, remote) = setup("publish-spellings");
        let first = commit(&repo, &local, MANIFEST);
        tag(&repo, "v1.2.0", first);
        push(&repo, &remote, "refs/tags/v1.2.0");
        let second = commit(&repo, &local, &format!("{MANIFEST}# other\n"));
        // Only on the remote: the local check alone would pass.
        tag(&repo, "1.2.0", second);
        push(&repo, &remote, "refs/tags/1.2.0");
        repo.find_reference("refs/tags/1.2.0").unwrap().delete().unwrap();
        let error = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(error.contains("`1.2.0` is"), "{error}");

        tag(&repo, "1.2.0", second);
        let error = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(error.contains("point at different commits"), "{error}");
    }

    #[test]
    fn dependencies_are_checked_against_the_index() {
        let (_workspace, local, repo, remote) = setup("publish-deps");
        let first = commit(
            &repo,
            &local,
            &format!("{MANIFEST}\n[require]\n\"github.com/example/io\" = \"^1\"\n"),
        );
        tag(&repo, "v1.2.0", first);
        push(&repo, &remote, "refs/tags/v1.2.0");
        let error = check_release(&local, NAME, &remote, |deps, taro| {
            assert_eq!(deps[0].name, "github.com/example/io");
            assert_eq!(*taro, semver::Version::new(0, 1, 0));
            Err("its dependency 'github.com/example/io' is not in the index".into())
        })
        .unwrap_err();
        assert!(error.contains("is not in the index"), "{error}");
    }

    #[test]
    fn releases_pass_the_sync_bot_checks() {
        let (_workspace, local, repo, remote) = setup("publish-describe");
        let first = commit(
            &repo,
            &local,
            &format!(
                "{MANIFEST}\n[require]\n\"github.com/example/io\" = {{ branch = \"main\" }}\n"
            ),
        );
        tag(&repo, "v1.2.0", first);
        push(&repo, &remote, "refs/tags/v1.2.0");
        let error = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(
            error.contains("is not a plain version requirement"),
            "{error}"
        );

        let no_version = "[package]\nname = \"github.com/example/dep\"\nkind = \"library\"\n";
        commit(&repo, &local, no_version);
        let error = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(error.contains("has no `version`"), "{error}");
    }

    #[test]
    fn releases_declare_a_taro_version_this_taro_builds() {
        let (_workspace, local, repo, remote) = setup("publish-taro");
        let first = commit(&repo, &local, &MANIFEST.replace("taro = \"0.1.0\"\n", ""));
        tag(&repo, "v1.2.0", first);
        push(&repo, &remote, "refs/tags/v1.2.0");
        let error = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(error.contains("has no `taro` field"), "{error}");

        let second = commit(&repo, &local, &MANIFEST.replace("0.1.0", "99.0.0"));
        tag(&repo, "v1.2.0", second);
        push(&repo, &remote, "+refs/tags/v1.2.0");
        let error = check_release(&local, NAME, &remote, no_deps).unwrap_err();
        assert!(error.contains("newer than this Taro"), "{error}");
    }

    #[test]
    fn only_indexable_packages_publish() {
        let workspace = TempDir::new("publish-name");
        std::fs::write(
            workspace.join("package.toml"),
            "[package]\nname = \"gitlab.com/example/dep\"\nkind = \"library\"\n",
        )
        .unwrap();
        assert!(
            package_name(&workspace)
                .unwrap_err()
                .contains("not an indexable package name")
        );
    }

    #[test]
    fn index_issues_go_to_the_github_index() {
        assert_eq!(
            index_repository("https://github.com/Mantton/taro-index.git").unwrap(),
            "Mantton/taro-index"
        );
        assert_eq!(index_repository("https://github.com/a/b").unwrap(), "a/b");
        assert!(index_repository("/srv/index").is_err());
        assert!(index_repository("https://example.com/a/b.git").is_err());
        assert!(index_repository("https://github.com/a/b?token=SECRET").is_err());
        assert!(index_repository("https://github.com/a/b/c").is_err());
        let err = index_repository("https://alice:SECRET@example.com/a/b.git?t=SECRET").unwrap_err();
        assert!(!err.contains("SECRET"), "{err}");
        assert_eq!(
            new_issue_url("a/b", "sync: github.com/x/y", "line one\nline `two`"),
            "https://github.com/a/b/issues/new?title=sync%3A%20github.com%2Fx%2Fy&body=line%20one%0Aline%20%60two%60"
        );
    }
}
