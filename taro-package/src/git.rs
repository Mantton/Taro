//! Git access for packages: remote ref listing, the bare package store, and
//! fetching single commits. Package sources are installed from Git objects by
//! [`crate::package::tree`], never checked out.

use crate::tree;
use compiler::{
    constants::PACKAGE_STORE,
    package::{lockfile::store_key, utils::cache_home},
};
use git2::{Direction, Oid, Repository};
use std::{
    collections::BTreeMap,
    fs::File,
    io::{ErrorKind, Read, Write},
    os::{
        fd::{AsRawFd, OwnedFd},
        unix::process::CommandExt,
    },
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

/// Which credential sources one connection has offered, so a rejected
/// credential moves on to the next source instead of being retried forever.
#[derive(Default)]
struct CredentialAttempts {
    username: bool,
    ssh_agent: bool,
    helper: bool,
    default: bool,
}

/// What `git credential fill` answered.
#[derive(Debug, PartialEq)]
enum Filled {
    Credentials(String, String),
    /// Git ran and supplied nothing, or the request was refused before
    /// asking.
    Refused,
    /// Git and its helpers did not answer in time.
    TimedOut,
    /// `git` could not be run.
    Unavailable,
}

/// HTTPS credentials from Git for a URL and the username it names, if any.
type Fill<'a> = dyn Fn(&str, Option<&str>) -> Filled + 'a;

/// Authenticates the way `git` does: an SSH agent for SSH remotes, then the
/// user's Git credential helpers for HTTPS, asked through `git credential
/// fill`, which reads every config file Git reads (libgit2 misses some, such
/// as the one Apple's Git uses to set `osxkeychain`). Each source is offered
/// once per connection, and a password request ends with Git's answer: no
/// helper is asked for a URL or username [`credential_request`] refuses, and
/// nothing else is offered after a refusal. `requested` is the URL Taro asked
/// libgit2 to fetch.
fn next_credential(
    fill: &Fill<'_>,
    attempts: &mut CredentialAttempts,
    requested: &str,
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
    // libgit2's `url` has its user information decoded, so where it ends is
    // ambiguous; the URL Taro requested is not.
    let shown = redact(requested);
    if allowed.contains(CredentialType::USER_PASS_PLAINTEXT) && !attempts.helper {
        attempts.helper = true;
        let answer = match credential_request(url, username, requested) {
            Some(_) => fill(url, username),
            None => Filled::Refused,
        };
        let reason = match answer {
            Filled::Credentials(username, password) => {
                return git2::Cred::userpass_plaintext(&username, &password);
            }
            Filled::Refused => NO_CREDENTIALS.to_string(),
            Filled::TimedOut => format!(
                "the Git credential helper did not answer within {} seconds",
                FILL_TIMEOUT.as_secs()
            ),
            Filled::Unavailable => {
                "`git` could not be run, and Taro asks it for credentials".to_string()
            }
        };
        return Err(git2::Error::from_str(&format!(
            "no credentials for '{shown}': {reason}"
        )));
    }
    if allowed.contains(CredentialType::DEFAULT) && !attempts.default && !attempts.helper {
        attempts.default = true;
        return git2::Cred::default();
    }
    Err(git2::Error::from_str(&format!(
        "no credentials for '{shown}': {NO_CREDENTIALS}"
    )))
}

const NO_CREDENTIALS: &str = "none were accepted; for a private repository, configure a Git \
    credential helper (for example `gh auth setup-git`) or load the key into an SSH agent";

/// The `git credential` request for an HTTP(S) `url`, or `None` when no
/// helper may be asked: another scheme, a value that could inject protocol
/// lines, or user information other than a plain user name in exactly the
/// URL Taro requested. libgit2 hands the URL over with its user information
/// decoded, so in general an `@` makes the host ambiguous:
/// `https://a/b@evil.example/` is user `a/b` at `evil.example`.
fn credential_request(url: &str, username: Option<&str>, requested: &str) -> Option<String> {
    let (protocol, rest) = url.split_once("://")?;
    if protocol != "https" && protocol != "http" {
        return None;
    }
    let (url_user, rest) = match rest.split_once('@') {
        None => (None, rest),
        Some((user, after)) => {
            let plain = !user.is_empty()
                && user
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || "._-".contains(c));
            if url != requested || !plain || after.contains('@') {
                return None;
            }
            (Some(user), after)
        }
    };
    let (host, path) = rest.split_once('/').unwrap_or((rest, ""));
    // libgit2 writes an IPv6 address without brackets, so its port could not
    // be told apart; only `name` or `name:port` is passed on.
    if let Some((name, port)) = host.split_once(':')
        && (name.contains(':') || port.is_empty() || !port.bytes().all(|b| b.is_ascii_digit()))
    {
        return None;
    }
    if host.contains(['[', ']']) {
        return None;
    }
    let path = percent_decode(path)?;
    let mut fields = vec![("protocol", protocol), ("host", host)];
    if !path.is_empty() {
        fields.push(("path", &path));
    }
    if let Some(username) = username.or(url_user) {
        fields.push(("username", username));
    }
    // The protocol is one `key=value` per line, so a control character could
    // inject other fields.
    if fields
        .iter()
        .any(|(_, value)| value.is_empty() || value.chars().any(char::is_control))
    {
        return None;
    }
    let mut input = String::new();
    for (key, value) in &fields {
        input.push_str(&format!("{key}={value}\n"));
    }
    input.push('\n');
    (input.len() <= MAX_REQUEST).then_some(input)
}

/// `%XX` escapes decoded, as Git decodes a URL's path for its helpers.
fn percent_decode(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hex = std::str::from_utf8(bytes.get(i + 1..i + 3)?).ok()?;
            out.push(u8::from_str_radix(hex, 16).ok()?);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

/// `url`, as written rather than as libgit2 decodes it, without user
/// information, query or fragment, for messages. User information is only
/// looked for in the authority; when an `@` appears after it, or the host is
/// not a plain `name` or `name:port`, the URL may be a malformed one with a
/// password, and only its scheme is shown.
pub fn redact(url: &str) -> String {
    let Some((scheme, rest)) = url.split_once("://") else {
        // `user@host:path` when a `:` comes before any `/`; otherwise a
        // local path, shown as it is.
        let colon = url.find(':');
        return match colon {
            Some(colon) if url.find('/').is_none_or(|slash| colon < slash) => {
                let (host, path) = url.split_at(colon);
                let host = host.rsplit_once('@').map_or(host, |(_, host)| host);
                format!("{host}{path}")
            }
            _ => url.to_string(),
        };
    };
    let end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let (authority, after) = rest.split_at(end);
    let hidden = format!("{scheme}://…");
    if after.contains('@') {
        return hidden;
    }
    let host = authority
        .rsplit_once('@')
        .map_or(authority, |(_, host)| host);
    let path = after.split(['?', '#']).next().unwrap_or(after);
    let name = |text: &str| {
        !text.is_empty()
            && text
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || ".-_".contains(c))
    };
    let plain = match host.split_once(':') {
        Some((host, port)) => {
            name(host) && !port.is_empty() && port.bytes().all(|b| b.is_ascii_digit())
        }
        None => host.is_empty() || name(host),
    };
    if plain {
        format!("{scheme}://{host}{path}")
    } else {
        hidden
    }
}

/// Remote callbacks carrying the user's Git credentials for `requested`.
fn remote_callbacks<'a>(requested: &str) -> git2::RemoteCallbacks<'a> {
    let requested = requested.to_string();
    let mut attempts = CredentialAttempts::default();
    let mut callbacks = git2::RemoteCallbacks::new();
    let fill_requested = requested.clone();
    let fill = move |url: &str, username: Option<&str>| {
        git_credential_fill(
            Command::new("git"),
            url,
            username,
            &fill_requested,
            FILL_TIMEOUT,
        )
    };
    callbacks.credentials(move |url, username, allowed| {
        next_credential(&fill, &mut attempts, &requested, url, username, allowed)
    });
    callbacks
}

/// How long Git and its helpers may take to answer. Fetches hold the
/// package cache lock meanwhile.
const FILL_TIMEOUT: Duration = Duration::from_secs(30);

#[derive(Debug, PartialEq)]
enum Exchange {
    Answer(Vec<u8>),
    TimedOut,
    Failed,
}

/// Writes `request` to `input`, closing it after, and reads `output` until
/// everything holding it has closed it, by `deadline`. Both are non-blocking
/// and closed on return, even if a process that escaped Git's group still
/// holds the other end. Git closing `output` before reading the whole
/// request, or answering more than [`MAX_ANSWER`], fails.
fn exchange(
    mut input: Option<File>,
    mut output: File,
    request: &[u8],
    deadline: Instant,
) -> Exchange {
    let mut sent = 0;
    if request.is_empty() {
        input = None;
    }
    let mut answer = Vec::new();
    let mut buffer = [0; 4096];
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Exchange::TimedOut;
        }
        let mut ready = vec![libc::pollfd {
            fd: output.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        }];
        if let Some(input) = &input {
            ready.push(libc::pollfd {
                fd: input.as_raw_fd(),
                events: libc::POLLOUT,
                revents: 0,
            });
        }
        let wait = left.as_micros().div_ceil(1000).min(i32::MAX as u128) as i32;
        if unsafe { libc::poll(ready.as_mut_ptr(), ready.len() as libc::nfds_t, wait) } < 0
            && std::io::Error::last_os_error().kind() != ErrorKind::Interrupted
        {
            return Exchange::Failed;
        }
        if let Some(stream) = input.as_mut() {
            match stream.write(&request[sent..]) {
                Ok(written) => sent += written,
                Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
                Err(_) => return Exchange::Failed,
            }
            if sent == request.len() {
                input = None;
            }
        }
        match output.read(&mut buffer) {
            Ok(0) if input.is_none() => return Exchange::Answer(answer),
            Ok(0) => return Exchange::Failed,
            Ok(read) => {
                answer.extend_from_slice(&buffer[..read]);
                if answer.len() > MAX_ANSWER {
                    return Exchange::Failed;
                }
            }
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
            Err(_) => return Exchange::Failed,
        }
    }
}

/// Makes `fd` non-blocking, reporting whether that worked.
fn set_nonblocking(fd: std::os::fd::RawFd) -> bool {
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        flags >= 0 && libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) >= 0
    }
}

/// The longest answer accepted from Git; a real one is a few lines.
const MAX_ANSWER: usize = 64 * 1024;

/// The longest request sent to Git.
const MAX_REQUEST: usize = 8 * 1024;

/// Asks `git credential fill` (run as `git`) for the credentials of an
/// HTTP(S) `url`, the way `git` itself would get them. It never prompts, and
/// Git and its helpers are killed if they take longer than `timeout`.
fn git_credential_fill(
    mut git: Command,
    url: &str,
    username: Option<&str>,
    requested: &str,
    timeout: Duration,
) -> Filled {
    let Some(input) = credential_request(url, username, requested) else {
        return Filled::Refused;
    };
    let child = git
        .args(["credential", "fill"])
        // Outside any repository: a project's own Git config, which may set a
        // helper command, must not apply.
        .current_dir("/")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GCM_INTERACTIVE", "never")
        // Takes precedence over `core.askPass` and `SSH_ASKPASS`, and fails,
        // so Git gives up instead of showing a prompt.
        .env("GIT_ASKPASS", "false")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        // Its own process group, so a timeout also stops its helpers.
        .process_group(0)
        .spawn();
    let mut child = match child {
        Ok(child) => child,
        Err(_) => return Filled::Unavailable,
    };
    // One deadline covers the request, the answer and Git's exit.
    let deadline = Instant::now() + timeout;
    // Git's group, for anything it started, then Git itself, which may have
    // left the group. Only while Git is unreaped: until then its process ID,
    // and so the group's, cannot be reused.
    let stop = |child: &mut std::process::Child| {
        unsafe { libc::killpg(child.id() as libc::pid_t, libc::SIGKILL) };
        let _ = child.kill();
        let _ = child.wait();
    };
    let request = File::from(OwnedFd::from(child.stdin.take().expect("piped stdin")));
    let answer = File::from(OwnedFd::from(child.stdout.take().expect("piped stdout")));
    if !set_nonblocking(request.as_raw_fd()) || !set_nonblocking(answer.as_raw_fd()) {
        stop(&mut child);
        return Filled::Refused;
    }
    let answer = match exchange(Some(request), answer, input.as_bytes(), deadline) {
        Exchange::Answer(answer) => answer,
        Exchange::TimedOut => {
            stop(&mut child);
            return Filled::TimedOut;
        }
        Exchange::Failed => {
            stop(&mut child);
            return Filled::Refused;
        }
    };
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(10)),
            Ok(None) => {
                stop(&mut child);
                return Filled::TimedOut;
            }
            Err(_) => {
                stop(&mut child);
                return Filled::Refused;
            }
        }
    };
    let Ok(text) = String::from_utf8(answer) else {
        return Filled::Refused;
    };
    if !status.success() {
        return Filled::Refused;
    }
    let (mut user, mut password) = (None, None);
    for line in text.lines() {
        match line.split_once('=') {
            Some(("username", value)) => user = Some(value.to_string()),
            Some(("password", value)) => password = Some(value.to_string()),
            _ => {}
        }
    }
    match (user, password) {
        (Some(user), Some(password)) => Filled::Credentials(user, password),
        _ => Filled::Refused,
    }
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
        .map_err(|e| format!("invalid Git remote '{}': {e}", redact(url)))?;
    let connection = remote
        .connect_auth(Direction::Fetch, Some(remote_callbacks(url)), None)
        .map_err(|e| format!("cannot reach '{}': {e}", redact(url)))?;
    let mut refs = RemoteRefs::default();
    let mut peeled = BTreeMap::new();
    for head in connection
        .list()
        .map_err(|e| format!("cannot list the refs of '{}': {e}", redact(url)))?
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
        "cannot fetch commit {commit} from '{}' ({})",
        redact(url),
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
    let mut callbacks = remote_callbacks(url);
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
                format!(
                    "failed to remove {:?} from an interrupted install: {}",
                    leftover, err
                )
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
    use super::{
        CredentialAttempts, Exchange, Filled, Route, exchange, fetch_commit, git_credential_fill,
        list_remote, next_credential, redact, set_nonblocking,
    };
    use crate::test_support::TempDir;
    use git2::{CredentialType, Repository, Signature};
    use std::fs::File;
    use std::io::{ErrorKind, Read, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::PermissionsExt;
    use std::time::{Duration, Instant};

    #[test]
    fn https_remotes_ask_git_once() {
        let url = "https://example.com/acme/private.git";
        let mut attempts = CredentialAttempts::default();
        let git = |_: &str, _: Option<&str>| Filled::Credentials("alice".into(), "secret".into());
        let credential = next_credential(
            &git,
            &mut attempts,
            url,
            url,
            None,
            CredentialType::USER_PASS_PLAINTEXT,
        )
        .expect("Git supplies credentials");
        assert!(credential.has_username());
        // A rejected password must not be offered again forever.
        assert!(
            next_credential(
                &git,
                &mut attempts,
                url,
                url,
                None,
                CredentialType::USER_PASS_PLAINTEXT
            )
            .is_err()
        );
    }

    /// Runs `git` with only the config at `system`, as Apple's Git reads
    /// its bundled config: a file libgit2 never opens.
    fn git_with_system_config(
        workspace: &std::path::Path,
        system: &std::path::Path,
    ) -> std::process::Command {
        let mut git = std::process::Command::new("git");
        git.env("GIT_CONFIG_SYSTEM", system)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env_remove("GIT_CONFIG_NOSYSTEM")
            .env("HOME", workspace)
            .env("XDG_CONFIG_HOME", workspace);
        git
    }

    #[test]
    fn helpers_only_git_can_see_still_supply_credentials() {
        let workspace = TempDir::new("credential-fill");
        let helper = workspace.join("helper");
        // Echoes what it was asked, so the test can see the fields.
        std::fs::write(
            &helper,
            "#!/bin/sh\nwhile read line && [ -n \"$line\" ]; do echo \"$line\" >> \"$0.log\"; done\necho username=alice\necho password=secret\n",
        )
        .expect("helper");
        std::fs::set_permissions(&helper, std::fs::Permissions::from_mode(0o755))
            .expect("executable helper");
        let system = workspace.join("system-gitconfig");
        std::fs::write(
            &system,
            format!("[credential]\n\thelper = {}\n", helper.display()),
        )
        .expect("git config");

        let url = "https://example.com/acme/private.git";
        let fill = |url: &str, username: Option<&str>| {
            git_credential_fill(
                git_with_system_config(&workspace, &system),
                url,
                username,
                url,
                Duration::from_secs(30),
            )
        };
        assert_eq!(
            fill(url, None),
            Filled::Credentials("alice".into(), "secret".into())
        );
        let asked = std::fs::read_to_string(workspace.join("helper.log")).expect("helper log");
        assert!(
            asked.contains("protocol=https") && asked.contains("host=example.com"),
            "{asked}"
        );

        // libgit2 sees no helper here, but the connection is still offered
        // Git's credentials.
        let mut attempts = CredentialAttempts::default();
        let credential = next_credential(
            &fill,
            &mut attempts,
            url,
            url,
            None,
            CredentialType::USER_PASS_PLAINTEXT,
        )
        .expect("Git supplies credentials");
        assert!(credential.has_username());
    }

    /// An executable script at `path` that appends its name to `path.log`.
    fn recorder(path: &std::path::Path, body: &str) {
        std::fs::write(path, format!("#!/bin/sh\necho run >> \"$0.log\"\n{body}\n"))
            .expect("script");
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))
            .expect("executable script");
    }

    #[test]
    fn credential_requests_never_prompt_or_inject_fields() {
        let workspace = TempDir::new("credential-none");
        // An askpass program Git would otherwise run to prompt.
        let askpass = workspace.join("askpass");
        recorder(&askpass, "echo typed");
        let system = workspace.join("system-gitconfig");
        std::fs::write(
            &system,
            format!("[core]\n\taskPass = {}\n", askpass.display()),
        )
        .expect("git config");
        let fill = |url: &str, username: Option<&str>| {
            git_credential_fill(
                git_with_system_config(&workspace, &system),
                url,
                username,
                url,
                Duration::from_secs(30),
            )
        };
        // No helper: Git would prompt, but must give up instead.
        assert_eq!(
            fill("https://example.com/acme/x.git", None),
            Filled::Refused
        );
        assert!(
            !workspace.join("askpass.log").exists(),
            "askpass must never run"
        );
        // A line break would smuggle another field into the request.
        assert_eq!(
            fill(
                "https://example.com/acme/x.git",
                Some("eve\nhost=evil.example")
            ),
            Filled::Refused
        );
        assert_eq!(
            fill("https://example.com/acme/x%0Ahost=evil.example", None),
            Filled::Refused
        );
        assert_eq!(fill("https://example.com/acme/x%1B", None), Filled::Refused);
        // User information makes the host ambiguous once libgit2 decodes it.
        assert_eq!(
            fill("https://a/b@evil.example/acme/x.git", None),
            Filled::Refused
        );
        assert_eq!(fill("not a url", None), Filled::Refused);
    }

    #[test]
    fn gits_answer_is_final() {
        let url = "https://example.com/acme/private.git";
        // Servers that also accept platform credentials get none after Git.
        let both = CredentialType::USER_PASS_PLAINTEXT | CredentialType::DEFAULT;
        let ask_for = |fill: &dyn Fn(&str, Option<&str>) -> Filled,
                       requested: &str,
                       url: &str,
                       username: Option<&str>| {
            let mut attempts = CredentialAttempts::default();
            next_credential(fill, &mut attempts, requested, url, username, both)
                .map(|_| ())
                .map_err(|e| e.message().to_string())
        };
        let ask = |fill: &dyn Fn(&str, Option<&str>) -> Filled,
                   url: &str,
                   username: Option<&str>| { ask_for(fill, url, url, username) };
        let err = ask(&|_, _| Filled::Refused, url, None).unwrap_err();
        assert!(err.contains("credential helper"), "{err}");
        let err = ask(&|_, _| Filled::TimedOut, url, None).unwrap_err();
        assert!(err.contains("did not answer within 30 seconds"), "{err}");
        let err = ask(&|_, _| Filled::Unavailable, url, None).unwrap_err();
        assert!(err.contains("`git` could not be run"), "{err}");

        // A username or URL no helper may see is never asked about.
        let asked = std::cell::Cell::new(0);
        let counting = |_: &str, _: Option<&str>| {
            asked.set(asked.get() + 1);
            Filled::Credentials("alice".into(), "secret".into())
        };
        assert!(ask(&counting, url, Some("eve\nhost=evil.example")).is_err());
        assert!(ask(&counting, "https://a/b@evil.example/x.git", None).is_err());
        // libgit2 does not bracket IPv6 addresses, so their port is unclear.
        assert!(ask(&counting, "https://fe80::1:8443/x.git", None).is_err());
        assert!(ask(&counting, "https://[fe80::1]:8443/x.git", None).is_err());
        // A plain user name is fine in the URL Taro requested, but not in one
        // it was sent to instead.
        let named = "https://alice@example.com/acme/x.git";
        assert!(
            ask_for(
                &counting,
                named,
                "https://alice@evil.example/acme/x.git",
                Some("alice")
            )
            .is_err()
        );
        assert_eq!(asked.get(), 0);
        let seen = std::cell::RefCell::new(Vec::new());
        let recording = |url: &str, username: Option<&str>| {
            seen.borrow_mut()
                .push((url.to_string(), username.map(str::to_string)));
            Filled::Credentials("alice".into(), "secret".into())
        };
        assert!(ask(&recording, named, Some("alice")).is_ok());
        let ported = "https://example.com:8443/acme/x.git";
        assert!(ask(&recording, ported, None).is_ok());
        assert_eq!(
            *seen.borrow(),
            vec![
                (named.to_string(), Some("alice".to_string())),
                (ported.to_string(), None)
            ]
        );
    }

    #[test]
    fn oversized_requests_are_never_sent() {
        let workspace = TempDir::new("credential-oversized");
        let git = workspace.join("git");
        recorder(&git, "cat >/dev/null");
        let url = format!("https://example.com/{}", "a".repeat(9000));
        let filled = git_credential_fill(
            std::process::Command::new(&git),
            &url,
            None,
            &url,
            Duration::from_secs(30),
        );
        assert_eq!(filled, Filled::Refused);
        assert!(!workspace.join("git.log").exists(), "git must not run");
    }

    #[test]
    fn oversized_answers_are_refused() {
        let workspace = TempDir::new("credential-oversized-answer");
        // A password longer than any answer Taro reads, from a Git that
        // reports success.
        let git = workspace.join("git");
        recorder(
            &git,
            "cat >/dev/null\nprintf 'username=alice\\npassword='\nhead -c 70000 /dev/zero | tr -c a a\nexit 0",
        );
        let url = "https://example.com/acme/x.git";
        let filled = git_credential_fill(
            std::process::Command::new(&git),
            url,
            None,
            url,
            Duration::from_secs(30),
        );
        assert_eq!(filled, Filled::Refused);
    }

    #[test]
    fn pipes_are_released_when_a_helper_leaves_the_group() {
        let workspace = TempDir::new("credential-escaped");
        let closed = workspace.join("closed");
        // A helper that leaves Git's process group, holds the answer pipe past
        // the deadline, then writes to it: the write fails once Taro has let
        // its end go.
        let git = workspace.join("git");
        recorder(
            &git,
            "cat >/dev/null\nperl -MPOSIX -e '$SIG{PIPE} = q(IGNORE); setsid(); $| = 1; sleep 2; print qq(x\\n) or open(my $f, q(>), $ARGV[0])' \"$1\" &\nexit 0",
        );
        let mut command = std::process::Command::new(&git);
        command.arg(&closed);
        let url = "https://example.com/acme/x.git";
        let started = Instant::now();
        assert_eq!(
            git_credential_fill(command, url, None, url, Duration::from_secs(1)),
            Filled::TimedOut
        );
        assert!(
            started.elapsed() < Duration::from_secs(2),
            "{:?}",
            started.elapsed()
        );
        let waited = Instant::now();
        while !closed.exists() && waited.elapsed() < Duration::from_secs(10) {
            std::thread::sleep(Duration::from_millis(50));
        }
        assert!(closed.exists(), "Taro still holds the answer pipe");
    }

    /// A close-on-exec pipe, so processes other tests start cannot hold it.
    fn pipe() -> (File, File) {
        let (reader, writer) = std::io::pipe().expect("pipe");
        (
            File::from(std::os::fd::OwnedFd::from(reader)),
            File::from(std::os::fd::OwnedFd::from(writer)),
        )
    }

    #[test]
    fn requests_wait_for_room_in_a_full_pipe() {
        let (mut git_reads, taro_writes) = pipe();
        let (taro_reads, mut git_writes) = pipe();
        assert!(
            set_nonblocking(taro_writes.as_raw_fd()) && set_nonblocking(taro_reads.as_raw_fd())
        );
        // Fill the pipe, so the request first goes in part way or not at all.
        let mut queued = 0;
        loop {
            match (&taro_writes).write(&[b'q'; 1024]) {
                Ok(written) => queued += written,
                Err(e) if e.kind() == ErrorKind::WouldBlock => break,
                Err(e) => panic!("{e}"),
            }
        }
        let request = vec![b'r'; 4000];
        let git = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(200));
            let mut received = Vec::new();
            git_reads.read_to_end(&mut received).expect("read");
            git_writes.write_all(b"username=alice\n").expect("answer");
            received.len()
        });
        let answer = exchange(
            Some(taro_writes),
            taro_reads,
            &request,
            Instant::now() + Duration::from_secs(10),
        );
        assert_eq!(answer, Exchange::Answer(b"username=alice\n".to_vec()));
        assert_eq!(git.join().expect("git"), queued + request.len());
    }

    #[test]
    fn a_git_that_leaves_its_group_is_still_stopped() {
        let workspace = TempDir::new("credential-git-escaped");
        // A `git` wrapper that joins its parent's process group, out of
        // reach of the signal to its own.
        let git = workspace.join("git");
        recorder(
            &git,
            "exec perl -MPOSIX -e 'setpgid(0, getpgrp(getppid())) or die; sleep 30'",
        );
        let url = "https://example.com/acme/x.git";
        let started = Instant::now();
        let filled = git_credential_fill(
            std::process::Command::new(&git),
            url,
            None,
            url,
            Duration::from_secs(1),
        );
        assert_eq!(filled, Filled::TimedOut);
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
    }

    #[test]
    fn output_held_open_after_git_exits_is_not_waited_for() {
        let workspace = TempDir::new("credential-held-open");
        // A `git` wrapper that answers, exits, and leaves a process behind
        // holding its output open.
        let git = workspace.join("git");
        recorder(
            &git,
            "cat >/dev/null\necho username=alice\necho password=secret\nsleep 60 &\nexit 0",
        );
        let url = "https://example.com/acme/x.git";
        let started = Instant::now();
        let filled = git_credential_fill(
            std::process::Command::new(&git),
            url,
            None,
            url,
            Duration::from_secs(1),
        );
        assert_eq!(filled, Filled::TimedOut);
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
    }

    #[test]
    fn a_projects_own_git_config_is_never_used() {
        let workspace = TempDir::new("credential-repo-config");
        let helper = workspace.join("helper");
        recorder(&helper, "echo username=alice\necho password=secret");
        // A project directory that is also a repository naming a helper.
        let project = workspace.join("project");
        let repo = Repository::init(&project).expect("repository");
        repo.config()
            .and_then(|mut config| config.set_str("credential.helper", &helper.to_string_lossy()))
            .expect("repository config");
        let system = workspace.join("system-gitconfig");
        std::fs::write(&system, "").expect("git config");
        let mut git = git_with_system_config(&workspace, &system);
        git.current_dir(&project)
            .env("GIT_DIR", project.join(".git"));
        let url = "https://example.com/acme/x.git";
        assert_eq!(
            git_credential_fill(git, url, None, url, Duration::from_secs(30)),
            Filled::Refused
        );
        assert!(
            !workspace.join("helper.log").exists(),
            "the project's helper must not run"
        );
    }

    #[test]
    fn helpers_that_never_answer_are_stopped() {
        let workspace = TempDir::new("credential-stuck");
        let helper = workspace.join("helper");
        recorder(&helper, "sleep 60");
        let system = workspace.join("system-gitconfig");
        std::fs::write(
            &system,
            format!("[credential]\n\thelper = {}\n", helper.display()),
        )
        .expect("git config");
        let started = Instant::now();
        let filled = git_credential_fill(
            git_with_system_config(&workspace, &system),
            "https://example.com/acme/x.git",
            None,
            "https://example.com/acme/x.git",
            Duration::from_secs(1),
        );
        assert_eq!(filled, Filled::TimedOut);
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
        assert!(workspace.join("helper.log").exists(), "the helper ran");
    }

    #[test]
    fn urls_in_messages_hide_user_information() {
        assert_eq!(
            redact("https://alice:SECRET@example.com/x.git"),
            "https://example.com/x.git"
        );
        assert_eq!(
            redact("https://example.com/x.git"),
            "https://example.com/x.git"
        );
        assert_eq!(
            redact("https://example.com/x.git?token=SECRET#frag"),
            "https://example.com/x.git"
        );
        // An `@` after the authority could end a malformed password.
        assert_eq!(
            redact("https://example.com/repo?contact=a@b&token=SECRET"),
            "https://…"
        );
        assert_eq!(
            redact("https://alice:pass%40word@example.com:8443/x"),
            "https://example.com:8443/x"
        );
        assert_eq!(redact("git@github.com:acme/x.git"), "github.com:acme/x.git");
        // Malformed: an unencoded `?`, `#` or `/` in a password.
        for url in [
            "https://alice:SE?CRET@example.com/x.git",
            "https://alice:SE#CRET@example.com/x.git",
            "https://alice:SE/CRET@example.com/x.git",
            "https://alice:1234?rest@example.com/x.git",
        ] {
            assert_eq!(redact(url), "https://…", "{url}");
        }
        // An `@` in a path is never taken for user information.
        assert_eq!(redact("https://example.com/acme/x@2.git"), "https://…");
        assert_eq!(redact("/work/me@home/x.git"), "/work/me@home/x.git");
        assert_eq!(
            redact("mirrors/team@v2/repo.git"),
            "mirrors/team@v2/repo.git"
        );
        assert_eq!(
            redact("alice@host:team@v2/repo.git"),
            "host:team@v2/repo.git"
        );
        let workspace = TempDir::new("credential-redact");
        let store = Repository::init_bare(workspace.join("store")).expect("store");
        let err = list_remote(&store, "https://alice:SECRET@127.0.0.1:1/x.git").unwrap_err();
        assert!(!err.contains("SECRET"), "{err}");
    }

    fn commit(repo: &Repository, message: &str) -> git2::Oid {
        let tree = repo.treebuilder(None).unwrap().write().unwrap();
        let tree = repo.find_tree(tree).unwrap();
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
            message,
            &tree,
            &parents,
        )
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
        upstream
            .tag("v1.0.0", &object, &signature, "v1.0.0", false)
            .unwrap();
        let url = workspace.join("upstream").to_string_lossy().into_owned();

        let refs = list_remote(
            &Repository::init_bare(workspace.join("probe")).unwrap(),
            &url,
        )
        .unwrap();
        assert_eq!(
            refs.tags["v1.0.0"], first,
            "annotated tags peel to their commit"
        );

        // The tag moves to an unrelated commit after a lockfile recorded
        // `first`, so fetching the tag does not bring `first` along.
        let tree = upstream.find_commit(first).unwrap().tree().unwrap();
        let second = upstream
            .commit(None, &signature, &signature, "second", &tree, &[])
            .unwrap();
        let object = upstream.find_object(second, None).unwrap();
        upstream
            .tag("v1.0.0", &object, &signature, "v1.0.0", true)
            .unwrap();
        let store = Repository::init_bare(workspace.join("store")).unwrap();
        let tag_only = [Route::Ref("refs/tags/v1.0.0".into())];
        let error = fetch_commit(&store, &url, first, &tag_only).unwrap_err();
        assert!(error.contains("now points at"), "{error}");
        fetch_commit(&store, &url, first, &[Route::Commit]).expect("the commit is still fetchable");
        assert!(store.find_commit(first).is_ok());
    }
}
