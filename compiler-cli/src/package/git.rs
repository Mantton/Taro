use crate::package::{
    lockfile::canonical_git_cache_key,
    manifest::{RefSpec, ResolvedPackage, Selector},
    utils::{cache_home, canonicalize_git_url},
};
use compiler::constants::{PACKAGE_STORE, VCS_REMOTE_NAME};
use ecow::EcoString;
use git2::{Oid, Repository, build::CheckoutBuilder};
use std::path::PathBuf;

pub fn checkout_branch(repo: &git2::Repository, name: &str) -> Result<Oid, git2::Error> {
    let branch = repo.find_branch(name, git2::BranchType::Local)?;
    let refname = branch
        .get()
        .name()
        .ok_or_else(|| git2::Error::from_str("Non-UTF8 branch refname"))?;

    let oid = repo.refname_to_id(refname)?;

    // Attach HEAD to the branch, then update the working tree to match it.
    repo.set_head(refname)?;
    repo.checkout_head(Some(
        CheckoutBuilder::new().force(), // overwrite local changes; remove if you prefer "safe" checkout
    ))?;
    Ok(oid)
}

pub fn checkout_detached(
    repo: &git2::Repository,
    commit: &git2::Commit,
) -> Result<Oid, git2::Error> {
    // Put HEAD in detached state at the commit, then update the working tree to match it.
    repo.set_head_detached(commit.id())?;
    repo.checkout_head(Some(
        CheckoutBuilder::new().force(), // overwrite local changes; remove if you prefer "safe" checkout
    ))?;
    Ok(commit.id())
}

pub fn branch_exists(repo: &git2::Repository, name: &str) -> bool {
    repo.find_branch(name, git2::BranchType::Local).is_ok()
}

/// Reference: https://github.com/rust-lang/git2-rs/blob/master/examples/fetch.rs
/// Which credential sources one fetch has offered, so a rejected credential
/// moves on to the next source instead of being retried forever.
#[derive(Default)]
struct CredentialAttempts {
    username: bool,
    ssh_agent: bool,
    helper: bool,
    default: bool,
}

/// Authenticates the way `git` does: an SSH agent for SSH remotes, the
/// user's Git credential helpers for HTTPS, then the platform's default
/// credentials. Each source is offered once per fetch.
fn next_credential(
    config: Option<&git2::Config>,
    attempts: &mut CredentialAttempts,
    url: &str,
    username: Option<&str>,
    allowed: git2::CredentialType,
) -> Result<git2::Cred, git2::Error> {
    use git2::CredentialType;
    if allowed.contains(CredentialType::USERNAME) && !attempts.username {
        attempts.username = true;
        return git2::Cred::username(username.unwrap_or("git"));
    }
    if allowed.contains(CredentialType::SSH_KEY) && !attempts.ssh_agent {
        attempts.ssh_agent = true;
        return git2::Cred::ssh_key_from_agent(username.unwrap_or("git"));
    }
    if allowed.contains(CredentialType::USER_PASS_PLAINTEXT) && !attempts.helper {
        attempts.helper = true;
        if let Some(config) = config
            && let Ok(credential) = git2::Cred::credential_helper(config, url, username)
        {
            return Ok(credential);
        }
    }
    if allowed.contains(CredentialType::DEFAULT) && !attempts.default {
        attempts.default = true;
        return git2::Cred::default();
    }
    Err(git2::Error::from_str(&format!(
        "no credentials accepted for '{url}'; for a private repository, configure a Git \
         credential helper (for example `gh auth setup-git`) or load the key into an SSH agent"
    )))
}

/// Fetch options for package remotes, with the user's Git credentials.
fn fetch_options<'a>() -> git2::FetchOptions<'a> {
    let config = git2::Config::open_default().ok();
    let mut attempts = CredentialAttempts::default();
    let mut callbacks = git2::RemoteCallbacks::new();
    callbacks.credentials(move |url, username, allowed| {
        next_credential(config.as_ref(), &mut attempts, url, username, allowed)
    });
    let mut options = git2::FetchOptions::new();
    options.remote_callbacks(callbacks);
    options
}

/// Clones a package repository with the same credentials as [`fetch_repo`].
pub fn clone_repo(url: &str, path: &std::path::Path) -> Result<Repository, git2::Error> {
    git2::build::RepoBuilder::new()
        .fetch_options(fetch_options())
        .clone(url, path)
}

pub fn fetch_repo(repo: &git2::Repository) -> Result<(), git2::Error> {
    let mut remote = repo.find_remote(VCS_REMOTE_NAME)?;
    let mut fetch_options = fetch_options();
    fetch_options.download_tags(git2::AutotagOption::All); // Include all tags

    remote.fetch(
        &[
            "refs/heads/*:refs/remotes/origin/*",
            "refs/tags/*:refs/tags/*",
        ],
        Some(&mut fetch_options),
        None,
    )?;

    // Disconnect the underlying connection to prevent from idling.
    remote.disconnect()?;

    remote.update_tips(
        None,
        git2::RemoteUpdateFlags::UPDATE_FETCHHEAD,
        git2::AutotagOption::All,
        None,
    )?;

    Ok(())
}

pub fn repo_origin_url(repo: &Repository) -> Result<String, String> {
    let remote = repo
        .find_remote(VCS_REMOTE_NAME)
        .map_err(|e| format!("failed to lookup '{}': {}", VCS_REMOTE_NAME, e))?;
    let Some(url) = remote.url() else {
        return Err(format!("'{}' remote does not have a URL", VCS_REMOTE_NAME));
    };

    canonicalize_git_url(url)
}

pub fn ensure_repo_origin(repo: &Repository, expected_canonical_url: &str) -> Result<(), String> {
    let actual = repo_origin_url(repo)?;
    if actual == expected_canonical_url {
        Ok(())
    } else {
        Err(format!(
            "repository origin mismatch (expected '{}', found '{}')",
            expected_canonical_url, actual
        ))
    }
}

pub fn checkout_revision(repo: &Repository, revision: Oid) -> Result<(), String> {
    let commit = repo
        .find_commit(revision)
        .map_err(|_| format!("unable to locate locked revision {}", revision))?;
    checkout_detached(repo, &commit)
        .map(|_| ())
        .map_err(|e| format!("failed to checkout locked revision {}: {}", revision, e))
}

pub fn revision_exists(repo: &Repository, revision: Oid) -> bool {
    repo.find_commit(revision).is_ok()
}

pub fn checkout_refspec(
    repo: &Repository,
    refspec: &RefSpec,
) -> Result<(git2::Oid, Selector), git2::Error> {
    if repo.is_bare() {
        return Err(git2::Error::from_str(
            "Cannot checkout in a bare repository",
        ));
    }

    match refspec {
        RefSpec::Commit(revision) => {
            let commit = repo.revparse_single(&revision)?.peel_to_commit()?;
            let oid = checkout_detached(repo, &commit)?;
            return Ok((oid, Selector::Commit(oid)));
        }
        RefSpec::Tag(tag) => {
            // Try a fully qualified tag ref first; fall back to generic revparse.
            let obj = repo
                .revparse_single(&format!("refs/tags/{tag}"))
                .or_else(|_| repo.revparse_single(&tag))?;
            let commit = obj.peel_to_commit()?;
            let oid = checkout_detached(repo, &commit)?;
            return Ok((oid, Selector::Tag(tag.clone())));
        }
        RefSpec::Branch(name) => {
            let oid = checkout_branch(repo, &name)?;
            return Ok((oid, Selector::Branch(name.clone())));
        }
        RefSpec::DefaultBranch => {
            if branch_exists(repo, "main") {
                checkout_branch(repo, "main").map(|oid| (oid, Selector::Branch("main".into())))
            } else if branch_exists(repo, "master") {
                checkout_branch(repo, "master").map(|oid| (oid, Selector::Branch("master".into())))
            } else if let Ok(head) = repo.head() {
                if head.is_branch() {
                    if let Some(name) = head.shorthand() {
                        return checkout_branch(repo, name)
                            .map(|oid| (oid, Selector::Branch(name.into())));
                    }
                }
                Err(git2::Error::from_str(
                    "No 'main' or 'master' found, and HEAD is not a local branch",
                ))
            } else {
                Err(git2::Error::from_str(
                    "No 'main' or 'master' found, and no usable HEAD",
                ))
            }
        }
        RefSpec::Version(version_req) => {
            checkout_version_req(repo, version_req).map(|(oid, tag)| (oid, Selector::Tag(tag)))
        }
    }
}

fn checkout_version_req(
    repo: &Repository,
    req: &semver::VersionReq,
) -> Result<(Oid, EcoString), git2::Error> {
    checkout_version_reqs(repo, std::slice::from_ref(req))
}

pub fn checkout_version_reqs(
    repo: &Repository,
    reqs: &[semver::VersionReq],
) -> Result<(Oid, EcoString), git2::Error> {
    let tag = best_tag_for_version_reqs(repo, reqs)?;
    let obj = repo
        .revparse_single(&format!("refs/tags/{tag}"))
        .or_else(|_| repo.revparse_single(&tag))?; // fallback if tag is peeled
    let commit = obj.peel_to_commit()?;
    checkout_detached(repo, &commit).map(|oid| (oid, tag.into()))
}

fn best_tag_for_version_reqs(
    repo: &Repository,
    reqs: &[semver::VersionReq],
) -> Result<String, git2::Error> {
    let names = repo.tag_names(None)?; // all tag names
    let mut candidates: Vec<(semver::Version, String)> = Vec::new();

    for name in names.iter().flatten() {
        if let Some(ver) = parse_tag_version(name) {
            if reqs.iter().all(|req| req.matches(&ver)) {
                candidates.push((ver, name.to_string()));
            }
        }
    }

    if candidates.is_empty() {
        return Err(git2::Error::from_str(&format!(
            "No tag satisfies version requirements: {}",
            reqs.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )));
    }

    // Pick the highest semver that matches the requirement
    candidates.sort_by(|a, b| a.0.cmp(&b.0));
    let (_v, name) = candidates.pop().unwrap();
    Ok(name)
}

pub fn parse_tag_version(tag: &str) -> Option<semver::Version> {
    // Accept "1.2.3" or "v1.2.3"
    semver::Version::parse(tag).ok().or_else(|| {
        tag.strip_prefix('v')
            .and_then(|s| semver::Version::parse(s).ok())
    })
}

/// Installs `revision` as the package's source directory. The caller holds the
/// package cache lock.
pub fn install_revision(package: ResolvedPackage, revision: Oid) -> Result<PathBuf, String> {
    let canonical_url = match &package.source {
        crate::package::manifest::ResolvedSource::Git { url, .. } => canonicalize_git_url(url)?,
        _ => {
            return Err(format!(
                "install_revision only supports git packages (got '{}')",
                package.package.0
            ));
        }
    };
    let source = cache_home()?
        .join(PACKAGE_STORE)
        .join(canonical_git_cache_key(&package.package.0, &canonical_url));

    let destination = package.path()?;

    let repo = Repository::open(&source).map_err(|err| {
        format!(
            "failed to open source for '{}' @ {:?}: {}",
            package.package.0, source, err
        )
    })?;

    // Find Commit
    // Resolve the commit (use `find_commit` for an Oid)
    let commit = repo.find_commit(revision).map_err(|_| {
        format!(
            "unable to locate revision {} of package {}",
            revision, package.package.0
        )
    })?;

    // We need a working directory to materialize files
    let workdir = repo.workdir().ok_or_else(|| {
        format!(
            "source repository at {:?} is bare; cannot checkout to working directory",
            source
        )
    })?;

    // Detach HEAD at the requested commit and checkout files
    repo.set_head_detached(commit.id())
        .map_err(|e| format!("failed to detach HEAD: {}", e))?;
    let mut co = CheckoutBuilder::new();
    co.force().remove_untracked(true).remove_ignored(true);
    repo.checkout_head(Some(&mut co))
        .map_err(|e| format!("failed to checkout tree: {}", e))?;

    // Copy into a staging directory and rename it into place, so a revision
    // directory only ever appears complete. Builds read installed sources
    // without the cache lock, so an installed revision is never rewritten in
    // place; a damaged one is swapped out whole.
    let parent = destination
        .parent()
        .ok_or_else(|| format!("install location {:?} has no parent", destination))?;
    let file_name = destination
        .file_name()
        .ok_or_else(|| format!("install location {:?} has no name", destination))?
        .to_string_lossy()
        .into_owned();
    let staging = parent.join(format!(".{file_name}.installing"));
    let stale = parent.join(format!(".{file_name}.stale"));
    for leftover in [&staging, &stale] {
        if leftover.exists() {
            std::fs::remove_dir_all(leftover).map_err(|err| {
                format!("failed to remove {:?} from an interrupted install: {}", leftover, err)
            })?;
        }
    }
    std::fs::create_dir_all(&staging).map_err(|err| {
        format!(
            "failed to create install location for {}: {}",
            package.package.0, err
        )
    })?;

    // Copy the *working tree* contents (not the .git dir)
    let mut options = fs_extra::dir::CopyOptions::new();
    options.overwrite = true;
    options.content_only = true;
    fs_extra::dir::copy(workdir, &staging, &options).map_err(|err| {
        format!(
            "failed to copy directory from {:?} to {:?}: {}",
            workdir, staging, err
        )
    })?;

    // Remove any `.git` that may have been copied (extra safety)
    let git_dir = staging.join(".git");
    if git_dir.is_dir() {
        std::fs::remove_dir_all(&git_dir)
            .map_err(|err| format!("failed to remove .git at {:?}: {}", git_dir, err))?;
    }

    let replacing = destination.exists();
    if replacing {
        std::fs::rename(&destination, &stale).map_err(|err| {
            format!("failed to retire {:?}: {}", destination, err)
        })?;
    }
    std::fs::rename(&staging, &destination).map_err(|err| {
        format!("failed to move {:?} into place: {}", staging, err)
    })?;
    if replacing {
        std::fs::remove_dir_all(&stale)
            .map_err(|err| format!("failed to remove {:?}: {}", stale, err))?;
    }

    Ok(destination)
}

#[cfg(test)]
mod tests {
    use super::{CredentialAttempts, next_credential};
    use crate::test_support::TempDir;
    use git2::CredentialType;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn https_remotes_ask_the_git_credential_helper_once() {
        let workspace = TempDir::new("credential-helper");
        let helper = workspace.join("helper");
        std::fs::write(&helper, "#!/bin/sh\necho username=alice\necho password=secret\n")
            .expect("helper");
        std::fs::set_permissions(&helper, std::fs::Permissions::from_mode(0o755))
            .expect("executable helper");
        let config_path = workspace.join("gitconfig");
        std::fs::write(
            &config_path,
            format!("[credential]\n\thelper = {}\n", helper.display()),
        )
        .expect("git config");
        let config = git2::Config::open(&config_path).expect("open config");

        let url = "https://example.com/acme/private.git";
        let mut attempts = CredentialAttempts::default();
        let credential = next_credential(
            Some(&config),
            &mut attempts,
            url,
            None,
            CredentialType::USER_PASS_PLAINTEXT,
        )
        .expect("the helper supplies credentials");
        assert!(credential.has_username());

        // A rejected password must not be offered again forever.
        assert!(
            next_credential(
                Some(&config),
                &mut attempts,
                url,
                None,
                CredentialType::USER_PASS_PLAINTEXT,
            )
            .is_err()
        );
    }
}
