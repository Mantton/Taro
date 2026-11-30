//! Git access for packages: remote ref listing, the bare package store, and
//! fetching single commits. Package sources are installed from Git objects by
//! [`crate::package::tree`], never checked out.

use crate::tree;
use compiler::{
    constants::PACKAGE_STORE,
    package::{lockfile::store_key, utils::cache_home},
};
use git2::{Direction, Oid, Repository};
use std::{collections::BTreeMap, path::Path};

/// Which credential sources one connection has offered, so a rejected
/// credential moves on to the next source instead of being retried forever.
#[derive(Default)]
struct CredentialAttempts {
    username: bool,
    ssh_agent: bool,
    helper: bool,
    default: bool,
}

/// Authenticates the way `git` does: an SSH agent for SSH remotes, the
/// user's Git credential helpers for HTTPS, then the platform's default
/// credentials. Each source is offered once per connection.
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

/// Remote callbacks carrying the user's Git credentials.
fn remote_callbacks<'a>() -> git2::RemoteCallbacks<'a> {
    let config = git2::Config::open_default().ok();
    let mut attempts = CredentialAttempts::default();
    let mut callbacks = git2::RemoteCallbacks::new();
    callbacks.credentials(move |url, username, allowed| {
        next_credential(config.as_ref(), &mut attempts, url, username, allowed)
    });
    callbacks
}

/// libgit2's local transport cannot make shallow fetches.
fn is_local(url: &str) -> bool {
    url.starts_with('/') || url.starts_with("file://") || url.starts_with('.')
}

/// The bare repository that holds fetched commits of `package`. The caller
/// holds the package cache lock.
pub fn open_store(package: &str) -> Result<Repository, String> {
    let root = cache_home()?.join(PACKAGE_STORE);
    let path = root.join(store_key(package));
    if path.exists() {
        Repository::open_bare(&path)
            .map_err(|e| format!("cannot open the package store '{}': {e}", path.display()))
    } else {
        std::fs::create_dir_all(&root)
            .map_err(|e| format!("cannot create the package store '{}': {e}", root.display()))?;
        Repository::init_bare(&path)
            .map_err(|e| format!("cannot create the package store '{}': {e}", path.display()))
    }
}

/// A remote's refs, as `git ls-remote` reports them.
#[derive(Debug, Default)]
pub struct RemoteRefs {
    /// Tag name (without `refs/tags/`) to the commit it peels to.
    pub tags: BTreeMap<String, Oid>,
    /// Branch name (without `refs/heads/`) to its commit.
    pub branches: BTreeMap<String, Oid>,
    /// The branch the remote's `HEAD` points at.
    pub default_branch: Option<String>,
}

/// Lists `url`'s tags and branches without fetching any objects.
pub fn list_remote(store: &Repository, url: &str) -> Result<RemoteRefs, String> {
    let mut remote = store
        .remote_anonymous(url)
        .map_err(|e| format!("invalid Git remote '{url}': {e}"))?;
    let connection = remote
        .connect_auth(Direction::Fetch, Some(remote_callbacks()), None)
        .map_err(|e| format!("cannot reach '{url}': {e}"))?;
    let mut refs = RemoteRefs::default();
    let mut peeled = BTreeMap::new();
    for head in connection
        .list()
        .map_err(|e| format!("cannot list the refs of '{url}': {e}"))?
    {
        let name = head.name();
        if let Some(tag) = name.strip_prefix("refs/tags/") {
            match tag.strip_suffix("^{}") {
                Some(tag) => {
                    peeled.insert(tag.to_string(), head.oid());
                }
                None => {
                    refs.tags.insert(tag.to_string(), head.oid());
                }
            }
        } else if let Some(branch) = name.strip_prefix("refs/heads/") {
            refs.branches.insert(branch.to_string(), head.oid());
        }
    }
    // An annotated tag is advertised twice; its `^{}` entry is the commit.
    for (tag, commit) in peeled {
        refs.tags.insert(tag, commit);
    }
    refs.default_branch = connection
        .default_branch()
        .ok()
        .and_then(|name| name.as_str().ok().map(str::to_string))
        .and_then(|name| name.strip_prefix("refs/heads/").map(str::to_string));
    Ok(refs)
}

/// How a commit may be requested from a remote.
#[derive(Debug, Clone)]
pub enum Route {
    /// The commit itself. Some servers refuse unadvertised commits.
    Commit,
    /// A ref the commit must peel to, such as `refs/tags/v1.2.0`.
    Ref(String),
}

/// Makes `commit` and its tree available in `store`, fetching it shallowly
/// from `url` by each route in turn. A ref route only counts when the ref
/// still peels to `commit`: a moved tag never substitutes other bytes.
pub fn fetch_commit(
    store: &Repository,
    url: &str,
    commit: Oid,
    routes: &[Route],
) -> Result<(), String> {
    if store.find_commit(commit).is_ok() {
        return Ok(());
    }
    let local = format!("refs/taro/{commit}");
    let mut failures = Vec::new();
    for route in routes {
        let source = match route {
            Route::Commit => commit.to_string(),
            Route::Ref(name) => name.clone(),
        };
        let refspec = format!("+{source}:{local}");
        if let Err(error) = fetch(store, url, &refspec, true) {
            failures.push(format!("{source}: {}", error.message()));
            continue;
        }
        let fetched = store
            .revparse_single(&local)
            .and_then(|object| object.peel_to_commit())
            .map(|found| found.id());
        match fetched {
            Ok(found) if found == commit => return Ok(()),
            Ok(found) => failures.push(format!("{source} now points at {found}")),
            Err(error) => failures.push(format!("{source}: {}", error.message())),
        }
    }
    Err(format!(
        "cannot fetch commit {commit} from '{url}' ({})",
        failures.join("; ")
    ))
}

/// Fetches `refspec` from `url` with the user's credentials, with only the
/// newest commit when `shallow` (and the transport supports it).
pub fn fetch(
    store: &Repository,
    url: &str,
    refspec: &str,
    shallow: bool,
) -> Result<(), git2::Error> {
    fetch_limited(store, url, refspec, shallow, None, None).map_err(|e| match e {
        FetchError::Git(e) => e,
        other => git2::Error::from_str(&other.to_string()),
    })
}

/// Why [`fetch_limited`] failed.
#[derive(Debug)]
pub enum FetchError {
    /// More than the allowed bytes arrived.
    TooLarge,
    /// The deadline passed during the download.
    TimedOut,
    Git(git2::Error),
}

impl std::fmt::Display for FetchError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FetchError::TooLarge => write!(f, "the download exceeded its size limit"),
            FetchError::TimedOut => write!(f, "the download ran out of time"),
            FetchError::Git(e) => e.fmt(f),
        }
    }
}

/// [`fetch`], aborting once more than `max_bytes` have been received or
/// `deadline` has passed. libgit2 only checks between received chunks; its
/// server timeouts bound a stalled connection.
pub fn fetch_limited(
    store: &Repository,
    url: &str,
    refspec: &str,
    shallow: bool,
    max_bytes: Option<usize>,
    deadline: Option<std::time::Instant>,
) -> Result<(), FetchError> {
    use std::sync::{
        Arc,
        atomic::{AtomicU8, Ordering},
    };
    const TOO_LARGE: u8 = 1;
    const TIMED_OUT: u8 = 2;
    let stopped = Arc::new(AtomicU8::new(0));
    let mut remote = store.remote_anonymous(url).map_err(FetchError::Git)?;
    let mut options = git2::FetchOptions::new();
    let mut callbacks = remote_callbacks();
    if max_bytes.is_some() || deadline.is_some() {
        let stopped = stopped.clone();
        callbacks.transfer_progress(move |progress| {
            let reason = if max_bytes.is_some_and(|max| progress.received_bytes() > max) {
                TOO_LARGE
            } else if deadline.is_some_and(|deadline| std::time::Instant::now() > deadline) {
                TIMED_OUT
            } else {
                return true;
            };
            stopped.store(reason, Ordering::Relaxed);
            false
        });
    }
    options.remote_callbacks(callbacks);
    options.download_tags(git2::AutotagOption::None);
    if shallow && !is_local(url) {
        options.depth(1);
    }
    // libgit2 reports an abort from the callback as a generic callback
    // error, so the flag says why it stopped.
    if let Err(e) = remote.fetch(&[refspec], Some(&mut options), None) {
        return Err(match stopped.load(Ordering::Relaxed) {
            TOO_LARGE => FetchError::TooLarge,
            TIMED_OUT => FetchError::TimedOut,
            _ => FetchError::Git(e),
        });
    }
    remote.disconnect().map_err(FetchError::Git)
}

/// Accepts `1.2.3` or `v1.2.3`.
pub fn parse_tag_version(tag: &str) -> Option<semver::Version> {
    let version = tag.strip_prefix('v').unwrap_or(tag);
    semver::Version::parse(version).ok()
}

/// Installs `commit` from `store` at `destination` and returns its tree
/// hash. With `expected`, a commit whose hash differs is rejected before
/// anything is written. The caller holds the package cache lock.
///
/// The sources are written to a staging directory and renamed into place, so
/// a revision directory only ever appears complete. Builds read installed
/// sources without the cache lock, so an installed revision is never
/// rewritten in place; a damaged one is swapped out whole.
pub fn install(
    store: &Repository,
    commit: Oid,
    destination: &Path,
    expected: Option<&str>,
) -> Result<String, String> {
    let entries = tree::entries(store, commit)?;
    let hash = tree::hash_entries(store, &entries)?;
    if let Some(expected) = expected
        && expected != hash
    {
        return Err(format!(
            "commit {commit} does not match the locked tree hash (expected '{expected}', found '{hash}')"
        ));
    }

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
    tree::write_entries(store, &entries, &staging)?;

    let replacing = destination.exists();
    if replacing {
        std::fs::rename(destination, &stale)
            .map_err(|err| format!("failed to retire {:?}: {}", destination, err))?;
    }
    std::fs::rename(&staging, destination)
        .map_err(|err| format!("failed to move {:?} into place: {}", staging, err))?;
    if replacing {
        std::fs::remove_dir_all(&stale)
            .map_err(|err| format!("failed to remove {:?}: {}", stale, err))?;
    }
    Ok(hash)
}

#[cfg(test)]
mod tests {
    use super::{CredentialAttempts, Route, fetch_commit, list_remote, next_credential};
    use crate::test_support::TempDir;
    use git2::{CredentialType, Repository, Signature};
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

    fn commit(repo: &Repository, message: &str) -> git2::Oid {
        let tree = repo.treebuilder(None).unwrap().write().unwrap();
        let tree = repo.find_tree(tree).unwrap();
        let signature = Signature::now("Taro Test", "taro@example.com").unwrap();
        let parents: Vec<_> = repo.head().ok().map(|head| head.peel_to_commit().unwrap()).into_iter().collect();
        let parents: Vec<_> = parents.iter().collect();
        repo.commit(Some("HEAD"), &signature, &signature, message, &tree, &parents)
            .unwrap()
    }

    #[test]
    fn empty_remotes_list_no_refs() {
        // git2 0.20 built a slice from the null pointer libgit2 returns for
        // a remote with no refs, which aborts debug builds.
        let workspace = TempDir::new("empty-remote");
        let remote = workspace.join("remote.git");
        Repository::init_bare(&remote).expect("remote");
        let store = Repository::init_bare(workspace.join("store")).expect("store");
        let refs = list_remote(&store, remote.to_str().unwrap()).expect("list");
        assert!(refs.tags.is_empty() && refs.branches.is_empty());
    }

    #[test]
    fn moved_tags_never_substitute_the_requested_commit() {
        let workspace = TempDir::new("moved-tag");
        let upstream = Repository::init(workspace.join("upstream")).unwrap();
        let first = commit(&upstream, "first");
        let signature = Signature::now("Taro Test", "taro@example.com").unwrap();
        let object = upstream.find_object(first, None).unwrap();
        upstream.tag("v1.0.0", &object, &signature, "v1.0.0", false).unwrap();
        let url = workspace.join("upstream").to_string_lossy().into_owned();

        let refs = list_remote(&Repository::init_bare(workspace.join("probe")).unwrap(), &url)
            .unwrap();
        assert_eq!(refs.tags["v1.0.0"], first, "annotated tags peel to their commit");

        // The tag moves to an unrelated commit after a lockfile recorded
        // `first`, so fetching the tag does not bring `first` along.
        let tree = upstream.find_commit(first).unwrap().tree().unwrap();
        let second = upstream
            .commit(None, &signature, &signature, "second", &tree, &[])
            .unwrap();
        let object = upstream.find_object(second, None).unwrap();
        upstream.tag("v1.0.0", &object, &signature, "v1.0.0", true).unwrap();
        let store = Repository::init_bare(workspace.join("store")).unwrap();
        let tag_only = [Route::Ref("refs/tags/v1.0.0".into())];
        let error = fetch_commit(&store, &url, first, &tag_only).unwrap_err();
        assert!(error.contains("now points at"), "{error}");
        fetch_commit(&store, &url, first, &[Route::Commit]).expect("the commit is still fetchable");
        assert!(store.find_commit(first).is_ok());
    }
}
