//! Placing a package's requests on compatible lines and choosing one version
//! per line, as `docs/design/package-versions.md` section 2 describes. This is
//! one resolver pass for one package name, with everything it needs from Git,
//! the index and the lockfile already gathered, so it does no I/O.

use git2::Oid;
use semver::{Version, VersionReq};
use std::collections::BTreeMap;

/// A compatible line: versions on one line are compatible, so a project holds
/// at most one copy of a package per line.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Line {
    /// Fixed selections and path overrides whose manifest has no `version`.
    Unversioned,
    /// `0.0.patch`.
    Patch(u64),
    /// `0.minor`.
    Minor(u64),
    /// `major`, from 1.
    Major(u64),
}

impl Line {
    /// The line `version` is on. Prerelease and build metadata do not change
    /// it: `2.0.0-rc.1` is on line 2.
    pub fn of(version: &Version) -> Line {
        match (version.major, version.minor) {
            (0, 0) => Line::Patch(version.patch),
            (0, minor) => Line::Minor(minor),
            (major, _) => Line::Major(major),
        }
    }

    pub fn of_optional(version: Option<&Version>) -> Line {
        version.map_or(Line::Unversioned, Line::of)
    }
}

impl std::fmt::Display for Line {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Line::Unversioned => f.write_str("unversioned"),
            Line::Patch(patch) => write!(f, "0.0.{patch}"),
            Line::Minor(minor) => write!(f, "0.{minor}"),
            Line::Major(major) => write!(f, "{major}"),
        }
    }
}

/// A release that may be selected: a buildable, non-yanked index version, or
/// a SemVer tag of an unindexed package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Candidate {
    pub version: Version,
    pub revision: Oid,
}

/// A selection the previous lock records for this package and URL.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Locked {
    pub revision: Oid,
    pub version: Option<Version>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Want {
    /// A SemVer request: satisfied only by a release.
    Release(VersionReq),
    /// A tag, branch, commit or default branch, already resolved to a commit
    /// whose manifest has `version`. `release` says whether that commit is a
    /// release of that version, which a SemVer request on its line needs.
    Fixed {
        revision: Oid,
        version: Option<Version>,
        release: bool,
    },
}

#[derive(Debug, Clone)]
pub struct Request<K> {
    pub key: K,
    /// How the request reads, for messages.
    pub text: String,
    pub want: Want,
    /// The entry in [`Input::locked`] its lock edge replays to.
    pub replayed: Option<usize>,
    /// Its lock edge replays to the root's path dependency.
    pub held_by_path: bool,
}

/// A root path dependency on this package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Override {
    pub version: Option<Version>,
}

#[derive(Debug, Clone)]
pub struct Input<K> {
    pub requests: Vec<Request<K>>,
    /// Gathered only when some request needs them; empty otherwise.
    pub candidates: Vec<Candidate>,
    /// The previous lock's entries for this package and URL.
    pub locked: Vec<Locked>,
    pub path: Option<Override>,
}

/// How one line's group resolved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Every request replayed to this lock entry.
    Locked(usize),
    /// The root's path dependency.
    Path,
    /// A fixed selection. `release` when the commit had to be, and is, the
    /// release of its version.
    Fixed {
        revision: Oid,
        release: bool,
    },
    /// The candidate at this index.
    Candidate(usize),
    Conflict(String),
}

#[derive(Debug, Clone)]
pub struct Placement<K> {
    /// The line each request was placed on, or why it could not be.
    pub requests: Vec<(K, Result<Line, String>)>,
    pub lines: BTreeMap<Line, Outcome>,
}

#[derive(Default)]
struct Group {
    requests: Vec<usize>,
    /// Requests placed here, as opposed to a line only a previous lock entry
    /// holds.
    live: bool,
    path: bool,
    fixed: Option<(Oid, bool)>,
    previous: Option<usize>,
    conflict: Option<String>,
}

/// Places every request on a line and resolves each line to one version.
pub fn place<K: Clone>(input: &Input<K>) -> Placement<K> {
    let requests = &input.requests;
    let mut assigned: Vec<Option<Result<Line, String>>> = vec![None; requests.len()];

    // A path dependency without a version overrides every request.
    if let Some(Override { version: None }) = &input.path {
        let mut lines = BTreeMap::new();
        lines.insert(Line::Unversioned, Outcome::Path);
        let requests = requests
            .iter()
            .map(|request| {
                let placed = match &request.want {
                    Want::Fixed { .. } => Err(format!(
                        "{} conflicts with the local package (the root, or its path dependency), which replaces it",
                        request.text
                    )),
                    Want::Release(_) => Ok(Line::Unversioned),
                };
                (request.key.clone(), placed)
            })
            .collect();
        return Placement { requests, lines };
    }
    let path_line = input
        .path
        .as_ref()
        .and_then(|path| path.version.as_ref())
        .map(Line::of);

    let mut groups: BTreeMap<Line, Group> = BTreeMap::new();
    if let Some(line) = path_line {
        let group = groups.entry(line).or_default();
        group.path = true;
        group.live = true;
    }

    // A selection without a version excludes SemVer requests, replayed or
    // not.
    let unversioned_fixed = requests
        .iter()
        .any(|request| matches!(request.want, Want::Fixed { version: None, .. }));
    let unversioned_conflict = |request: &Request<K>| {
        format!(
            "{} needs a release, but another request selects a commit whose manifest has no version",
            request.text
        )
    };

    // 1. Replayed lock edges, to a locked entry or the path dependency.
    for (index, request) in requests.iter().enumerate() {
        let line = match (request.replayed, request.held_by_path, path_line) {
            (Some(entry), _, _) => Line::of_optional(input.locked[entry].version.as_ref()),
            (None, true, Some(line)) => line,
            _ => continue,
        };
        if unversioned_fixed && matches!(request.want, Want::Release(_)) {
            assigned[index] = Some(Err(unversioned_conflict(request)));
            continue;
        }
        join(&mut groups, line, index, request);
        assigned[index] = Some(Ok(line));
    }

    // 2. Fixed selections, from their manifest's version.
    for (index, request) in requests.iter().enumerate() {
        if assigned[index].is_some() {
            continue;
        }
        if let Want::Fixed { version, .. } = &request.want {
            let line = Line::of_optional(version.as_ref());
            if Some(line) == path_line {
                assigned[index] = Some(Err(format!(
                    "{} conflicts with the local package (the root, or its path dependency), which replaces line {line}",
                    request.text
                )));
                continue;
            }
            join(&mut groups, line, index, request);
            assigned[index] = Some(Ok(line));
        }
    }

    // The candidates on each line; a path dependency is its line's only one.
    let on_line = |line: Line| -> Vec<Candidate> {
        if Some(line) == path_line {
            let version = input.path.as_ref().and_then(|path| path.version.clone());
            return version
                .map(|version| Candidate {
                    version,
                    revision: Oid::ZERO_SHA1,
                })
                .into_iter()
                .collect();
        }
        input
            .candidates
            .iter()
            .filter(|candidate| Line::of(&candidate.version) == line)
            .cloned()
            .collect()
    };
    let mut lines_with_candidates: Vec<Line> = input
        .candidates
        .iter()
        .map(|candidate| Line::of(&candidate.version))
        .chain(path_line)
        .collect();
    lines_with_candidates.sort();
    lines_with_candidates.dedup();

    // 3. SemVer requests that accept candidates on exactly one line.
    let mut several = Vec::new();
    for (index, request) in requests.iter().enumerate() {
        if assigned[index].is_some() {
            continue;
        }
        let Want::Release(req) = &request.want else {
            continue;
        };
        if unversioned_fixed {
            assigned[index] = Some(Err(unversioned_conflict(request)));
            continue;
        }
        let accepted: Vec<Line> = lines_with_candidates
            .iter()
            .copied()
            .filter(|&line| {
                on_line(line)
                    .iter()
                    .any(|candidate| req.matches(&candidate.version))
            })
            .collect();
        match accepted.as_slice() {
            [] => {
                assigned[index] = Some(Err(format!("no release satisfies {}", request.text)));
            }
            [line] => {
                join(&mut groups, *line, index, request);
                assigned[index] = Some(Ok(*line));
            }
            _ => several.push((index, accepted)),
        }
    }

    // 4. Lines the previous lock holds, below those with live requests.
    for (entry, locked) in input.locked.iter().enumerate() {
        let Some(version) = &locked.version else {
            continue;
        };
        if is_locked_candidate(&input.candidates, locked).is_none() {
            continue;
        }
        let group = groups.entry(Line::of(version)).or_default();
        group.previous.get_or_insert(entry);
    }

    // 5. Requests that accept several lines, those whose newest line is
    // oldest first, then by requirement: never by who made the request.
    let requirement = |index: usize| match &requests[index].want {
        Want::Release(req) => req.to_string(),
        Want::Fixed { .. } => String::new(),
    };
    several.sort_by_cached_key(|(index, lines)| (lines.last().copied(), requirement(*index)));
    for (index, accepted) in several {
        let request = &requests[index];
        let eligible: Vec<Line> = accepted
            .iter()
            .copied()
            .filter(|&line| {
                let members = groups
                    .get(&line)
                    .map(|group| group.requests.as_slice())
                    .unwrap_or(&[]);
                on_line(line).iter().any(|candidate| {
                    satisfies(candidate, &request.want)
                        && members
                            .iter()
                            .all(|&member| satisfies(candidate, &requests[member].want))
                })
            })
            .collect();
        let live = |line: &&Line| groups.get(line).is_some_and(|group| group.live);
        let held = |line: &&Line| groups.get(line).is_some_and(|group| !group.live);
        let line = eligible
            .iter()
            .rev()
            .find(live)
            .or_else(|| eligible.iter().rev().find(held))
            .or_else(|| eligible.last())
            .copied();
        match line {
            Some(line) => {
                join(&mut groups, line, index, request);
                assigned[index] = Some(Ok(line));
            }
            None => {
                assigned[index] = Some(Err(format!(
                    "no release satisfies {} together with the other requests on its lines",
                    request.text
                )));
            }
        }
    }

    // 6. One version per line.
    let mut lines = BTreeMap::new();
    for (line, group) in &groups {
        if !group.live {
            continue;
        }
        lines.insert(*line, resolve(input, *line, group, &on_line(*line)));
    }

    let requests = requests
        .iter()
        .zip(assigned)
        .map(|(request, placed)| {
            let placed = placed.unwrap_or_else(|| Err(format!("{} was not placed", request.text)));
            (request.key.clone(), placed)
        })
        .collect();
    Placement { requests, lines }
}

/// The candidate a locked entry still is: the same revision and version.
fn is_locked_candidate(candidates: &[Candidate], locked: &Locked) -> Option<usize> {
    candidates.iter().position(|candidate| {
        candidate.revision == locked.revision && Some(&candidate.version) == locked.version.as_ref()
    })
}

fn join<K>(groups: &mut BTreeMap<Line, Group>, line: Line, index: usize, request: &Request<K>) {
    let group = groups.entry(line).or_default();
    group.live = true;
    group.requests.push(index);
    if let Want::Fixed {
        revision, release, ..
    } = &request.want
    {
        match group.fixed {
            Some((fixed, _)) if fixed != *revision => {
                group.conflict.get_or_insert_with(|| {
                    format!("two requests on line {line} select different commits ({fixed} and {revision})")
                });
            }
            Some(_) => {}
            None => group.fixed = Some((*revision, *release)),
        }
    }
}

/// Whether choosing `candidate` satisfies `want`.
fn satisfies(candidate: &Candidate, want: &Want) -> bool {
    match want {
        Want::Release(req) => req.matches(&candidate.version),
        // The candidate must be the fixed commit as the version its manifest
        // declares: a commit can carry tags of other versions.
        Want::Fixed {
            revision,
            version,
            release,
        } => {
            *release
                && candidate.revision == *revision
                && version.as_ref() == Some(&candidate.version)
        }
    }
}

fn resolve<K>(input: &Input<K>, line: Line, group: &Group, candidates: &[Candidate]) -> Outcome {
    let requests: Vec<&Request<K>> = group
        .requests
        .iter()
        .map(|&index| &input.requests[index])
        .collect();
    let texts = || {
        requests
            .iter()
            .map(|request| request.text.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    if let Some(conflict) = &group.conflict {
        return Outcome::Conflict(conflict.clone());
    }
    let releases: Vec<&VersionReq> = requests
        .iter()
        .filter_map(|request| match &request.want {
            Want::Release(req) => Some(req),
            Want::Fixed { .. } => None,
        })
        .collect();

    // Every request replayed to one entry: keep it, without the index.
    if let Some(entry) = requests.first().and_then(|request| request.replayed)
        && requests
            .iter()
            .all(|request| request.replayed == Some(entry))
    {
        return Outcome::Locked(entry);
    }
    if group.path {
        let version = input.path.as_ref().and_then(|path| path.version.as_ref());
        let accepted =
            version.is_some_and(|version| releases.iter().all(|req| req.matches(version)));
        return if accepted {
            Outcome::Path
        } else {
            Outcome::Conflict(format!(
                "the local package (the root, or its path dependency) replaces line {line}, but not every request there accepts its version: {}",
                texts()
            ))
        };
    }
    if let Some((revision, release)) = group.fixed {
        if releases.is_empty() {
            return Outcome::Fixed {
                revision,
                release: false,
            };
        }
        let version = requests.iter().find_map(|request| match &request.want {
            Want::Fixed {
                revision: r,
                version,
                ..
            } if *r == revision => version.as_ref(),
            _ => None,
        });
        let accepted = release
            && version.is_some_and(|version| releases.iter().all(|req| req.matches(version)));
        return if accepted {
            Outcome::Fixed {
                revision,
                release: true,
            }
        } else if !release {
            Outcome::Conflict(format!(
                "line {line} needs a release, but {revision} is not one: {}",
                texts()
            ))
        } else {
            Outcome::Conflict(format!(
                "no single version on line {line} satisfies {}",
                texts()
            ))
        };
    }
    let fits = |candidate: &Candidate| releases.iter().all(|req| req.matches(&candidate.version));
    // The previous lock's selection on this line, if still a candidate of
    // the same version.
    let previous = input
        .locked
        .iter()
        .filter(|locked| Line::of_optional(locked.version.as_ref()) == line)
        .find_map(|locked| {
            is_locked_candidate(&input.candidates, locked)
                .filter(|&index| fits(&input.candidates[index]))
        });
    if let Some(index) = previous {
        return Outcome::Candidate(index);
    }
    let best = candidates
        .iter()
        .filter(|candidate| fits(candidate))
        .max_by(|a, b| a.version.cmp_precedence(&b.version));
    match best.and_then(|best| {
        input
            .candidates
            .iter()
            .position(|candidate| candidate == best)
    }) {
        Some(index) => Outcome::Candidate(index),
        None => Outcome::Conflict(format!(
            "no single version on line {line} satisfies {}",
            texts()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::{Candidate, Input, Line, Locked, Outcome, Override, Request, Want, place};
    use git2::Oid;
    use semver::{Version, VersionReq};

    fn version(text: &str) -> Version {
        Version::parse(text).unwrap()
    }

    fn oid(byte: u8) -> Oid {
        Oid::from_bytes(&[byte; 20]).unwrap()
    }

    /// Candidates `versions`, the nth at commit n + 1.
    fn candidates(versions: &[&str]) -> Vec<Candidate> {
        versions
            .iter()
            .enumerate()
            .map(|(index, text)| Candidate {
                version: version(text),
                revision: oid(index as u8 + 1),
            })
            .collect()
    }

    fn release(key: &'static str, req: &str) -> Request<&'static str> {
        Request {
            key,
            text: format!("{key} {req}"),
            want: Want::Release(VersionReq::parse(req).unwrap()),
            replayed: None,
            held_by_path: false,
        }
    }

    fn fixed(
        key: &'static str,
        revision: Oid,
        at: Option<&str>,
        release: bool,
    ) -> Request<&'static str> {
        Request {
            key,
            text: format!("{key} fixed"),
            want: Want::Fixed {
                revision,
                version: at.map(version),
                release,
            },
            replayed: None,
            held_by_path: false,
        }
    }

    fn input(requests: Vec<Request<&'static str>>, versions: &[&str]) -> Input<&'static str> {
        Input {
            requests,
            candidates: candidates(versions),
            locked: Vec::new(),
            path: None,
        }
    }

    /// Each request's line, and each line's chosen version (or outcome).
    fn run(input: &Input<&'static str>) -> (Vec<(&'static str, String)>, Vec<(String, String)>) {
        let placement = place(input);
        let requests = placement
            .requests
            .iter()
            .map(|(key, placed)| {
                (
                    *key,
                    placed
                        .as_ref()
                        .map_or_else(|e| format!("error: {e}"), Line::to_string),
                )
            })
            .collect();
        let lines = placement
            .lines
            .iter()
            .map(|(line, outcome)| {
                let outcome = match outcome {
                    Outcome::Candidate(index) => input.candidates[*index].version.to_string(),
                    other => format!("{other:?}"),
                };
                (line.to_string(), outcome)
            })
            .collect();
        (requests, lines)
    }

    fn owned(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect()
    }

    #[test]
    fn lines_follow_the_first_nonzero_component() {
        assert_eq!(Line::of(&version("2.4.1")), Line::Major(2));
        assert_eq!(Line::of(&version("2.0.0-rc.1")), Line::Major(2));
        assert_eq!(Line::of(&version("0.3.9")), Line::Minor(3));
        assert_eq!(Line::of(&version("0.0.4+build")), Line::Patch(4));
        assert!(Line::Patch(9) < Line::Minor(1) && Line::Minor(9) < Line::Major(1));
    }

    #[test]
    fn requests_on_different_lines_get_one_copy_each() {
        let input = input(
            vec![release("root", "^2"), release("a", "^1.1")],
            &["1.0.0", "1.4.0", "2.0.0", "2.3.0"],
        );
        let (requests, lines) = run(&input);
        assert_eq!(requests, vec![("root", "2".into()), ("a", "1".into())]);
        assert_eq!(lines, owned(&[("1", "1.4.0"), ("2", "2.3.0")]));
    }

    #[test]
    fn ranges_join_the_newest_line_already_in_use() {
        // `>=1, <3` and `>=2, <4` share line 2.
        let input = input(
            vec![release("a", ">=1, <3"), release("b", ">=2, <4")],
            &["1.0.0", "2.0.0", "3.0.0"],
        );
        let (requests, lines) = run(&input);
        assert_eq!(requests, vec![("a", "2".into()), ("b", "2".into())]);
        assert_eq!(lines, owned(&[("2", "2.0.0")]));
    }

    #[test]
    fn ranges_prefer_a_line_with_live_requests_over_a_newer_one() {
        let input = input(
            vec![release("a", "*"), release("b", "^1")],
            &["1.0.0", "2.0.0"],
        );
        let (requests, _) = run(&input);
        assert_eq!(requests, vec![("a", "1".into()), ("b", "1".into())]);
    }

    #[test]
    fn ranges_prefer_lines_the_lock_held_before_occupying_new_ones() {
        let mut input = input(vec![release("a", "*")], &["1.0.0", "2.0.0"]);
        input.locked = vec![Locked {
            revision: oid(1),
            version: Some(version("1.0.0")),
        }];
        let (requests, lines) = run(&input);
        assert_eq!(requests, vec![("a", "1".into())]);
        assert_eq!(lines, owned(&[("1", "1.0.0")]));
    }

    #[test]
    fn locked_revisions_are_preferred_while_they_satisfy_the_group() {
        let mut input = input(vec![release("a", "^1")], &["1.0.0", "1.1.0", "1.2.0"]);
        input.locked = vec![Locked {
            revision: oid(2),
            version: Some(version("1.1.0")),
        }];
        assert_eq!(run(&input).1, owned(&[("1", "1.1.0")]));
        input.requests = vec![release("a", "^1.2")];
        assert_eq!(run(&input).1, owned(&[("1", "1.2.0")]));
    }

    #[test]
    fn fully_replayed_groups_keep_their_lock_entry() {
        let mut replayed = release("a", "^1");
        replayed.replayed = Some(0);
        // The locked version is no longer a candidate (yanked, say).
        let mut input = input(vec![replayed], &["1.4.0"]);
        input.locked = vec![Locked {
            revision: oid(9),
            version: Some(version("1.0.0")),
        }];
        assert_eq!(run(&input).1, owned(&[("1", "Locked(0)")]));
        // A new request on the line resolves the group again.
        input.requests.push(release("b", "^1.2"));
        assert_eq!(run(&input).1, owned(&[("1", "1.4.0")]));
    }

    #[test]
    fn fixed_selections_need_a_release_beside_semver_requests() {
        let unreleased = input(
            vec![fixed("a", oid(7), Some("1.5.0"), false), release("b", "^1")],
            &["1.4.0"],
        );
        assert!(matches!(run(&unreleased).1[0].1.as_str(), s if s.starts_with("Conflict")));
        let released = input(
            vec![fixed("a", oid(1), Some("1.4.0"), true), release("b", "^1")],
            &["1.4.0"],
        );
        assert_eq!(
            run(&released).1,
            owned(&[(
                "1",
                &format!("Fixed {{ revision: {}, release: true }}", oid(1))
            )])
        );
        // Alone on its line, a fixed selection needs no release.
        let alone = input(
            vec![fixed("a", oid(7), Some("1.5.0"), false), release("b", "^2")],
            &["1.4.0", "2.0.0"],
        );
        let (_, lines) = run(&alone);
        assert_eq!(
            lines[0],
            (
                "1".into(),
                format!("Fixed {{ revision: {}, release: false }}", oid(7))
            )
        );
        assert_eq!(lines[1], ("2".into(), "2.0.0".into()));
    }

    #[test]
    fn different_fixed_commits_on_one_line_conflict() {
        let input = input(
            vec![
                fixed("a", oid(7), Some("1.5.0"), false),
                fixed("b", oid(8), Some("1.6.0"), false),
            ],
            &[],
        );
        assert!(run(&input).1[0].1.starts_with("Conflict"));
    }

    #[test]
    fn unversioned_fixed_selections_exclude_semver_requests() {
        let input = input(
            vec![fixed("a", oid(7), None, false), release("b", "^1")],
            &["1.0.0"],
        );
        let (requests, lines) = run(&input);
        assert_eq!(requests[0], ("a", "unversioned".into()));
        assert!(requests[1].1.starts_with("error:"));
        assert_eq!(
            lines,
            owned(&[(
                "unversioned",
                &format!("Fixed {{ revision: {}, release: false }}", oid(7))
            )])
        );
    }

    #[test]
    fn path_dependencies_replace_their_line() {
        let mut input = input(
            vec![release("a", "^1"), release("b", "^2")],
            &["1.0.0", "2.0.0"],
        );
        input.path = Some(Override {
            version: Some(version("1.3.0")),
        });
        let (requests, lines) = run(&input);
        assert_eq!(requests, vec![("a", "1".into()), ("b", "2".into())]);
        assert_eq!(lines, owned(&[("1", "Path"), ("2", "2.0.0")]));
        // Every request on its line must accept its version.
        input.requests[0] = release("a", "^1.4");
        assert!(
            run(&input).0[0]
                .1
                .starts_with("error: no release satisfies")
        );
        // An exact pin it would replace is a conflict.
        input.requests[0] = fixed("a", oid(1), Some("1.0.0"), true);
        assert!(run(&input).0[0].1.starts_with("error:"));
    }

    #[test]
    fn unversioned_path_dependencies_replace_every_request() {
        let mut input = input(
            vec![release("a", "^1"), release("b", "^2")],
            &["1.0.0", "2.0.0"],
        );
        input.path = Some(Override { version: None });
        let (requests, lines) = run(&input);
        assert_eq!(
            requests,
            vec![("a", "unversioned".into()), ("b", "unversioned".into())]
        );
        assert_eq!(lines, owned(&[("unversioned", "Path")]));
        input.requests.push(fixed("c", oid(1), Some("1.0.0"), true));
        assert!(run(&input).0[2].1.starts_with("error:"));
    }

    #[test]
    fn requests_nothing_satisfies_are_conflicts() {
        let input = input(vec![release("a", "^3")], &["1.0.0", "2.0.0"]);
        let (requests, lines) = run(&input);
        assert!(requests[0].1.starts_with("error: no release satisfies"));
        assert!(lines.is_empty());
    }

    #[test]
    fn prereleases_stay_on_their_line() {
        let input = input(vec![release("a", "^2.0.0-rc.1")], &["1.9.0", "2.0.0-rc.1"]);
        assert_eq!(run(&input).1, owned(&[("2", "2.0.0-rc.1")]));
    }

    #[test]
    fn range_order_never_depends_on_who_made_the_request() {
        // With line 1 in use, `>=1, <4` joins it and `>=2, <4` occupies line
        // 3, whichever parent's name sorts first.
        for (wide, narrow) in [("a", "b"), ("b", "a")] {
            let input = input(
                vec![
                    release("root", "^1"),
                    release(wide, ">=1, <4"),
                    release(narrow, ">=2, <4"),
                ],
                &["1.0.0", "2.0.0", "3.0.0"],
            );
            let (requests, _) = run(&input);
            assert_eq!(
                requests,
                vec![
                    ("root", "1".into()),
                    (wide, "1".into()),
                    (narrow, "3".into())
                ],
                "{wide} wide, {narrow} narrow"
            );
        }
    }

    #[test]
    fn unversioned_fixed_selections_exclude_replayed_semver_requests() {
        let mut replayed = release("a", "^1");
        replayed.replayed = Some(0);
        let mut input = input(vec![replayed, fixed("b", oid(7), None, false)], &["1.4.0"]);
        input.locked = vec![Locked {
            revision: oid(1),
            version: Some(version("1.4.0")),
        }];
        let (requests, _) = run(&input);
        assert!(
            requests[0].1.contains("whose manifest has no version"),
            "{requests:?}"
        );
    }

    #[test]
    fn edges_held_by_a_path_dependency_stay_on_its_line() {
        let mut held = release("a", "*");
        held.held_by_path = true;
        let mut input = input(vec![held, release("b", "^2")], &["2.0.0"]);
        input.path = Some(Override {
            version: Some(version("1.9.0")),
        });
        let (requests, lines) = run(&input);
        assert_eq!(requests, vec![("a", "1".into()), ("b", "2".into())]);
        assert_eq!(lines, owned(&[("1", "Path"), ("2", "2.0.0")]));
    }

    #[test]
    fn stale_lock_entries_neither_occupy_nor_choose_another_line() {
        // The entry says 1.0.0 but holds 2.0.0's commit.
        let mut input = input(vec![release("a", "*")], &["1.0.0", "2.0.0", "3.0.0"]);
        input.locked = vec![Locked {
            revision: oid(2),
            version: Some(version("1.0.0")),
        }];
        assert_eq!(
            run(&input),
            (vec![("a", "3".into())], owned(&[("3", "3.0.0")]))
        );
    }

    #[test]
    fn ranges_check_a_fixed_commit_as_the_version_it_declares() {
        // The fixed commit declares 1.0.0 but also carries a `v1.9.0` tag;
        // `>=1.8, <3` belongs on line 2, not on the fixed commit's line.
        let candidates = vec![
            Candidate {
                version: version("1.0.0"),
                revision: oid(1),
            },
            Candidate {
                version: version("1.9.0"),
                revision: oid(1),
            },
            Candidate {
                version: version("2.0.0"),
                revision: oid(3),
            },
        ];
        let input = Input {
            requests: vec![
                fixed("a", oid(1), Some("1.0.0"), true),
                release("b", ">=1.8, <3"),
            ],
            candidates,
            locked: Vec::new(),
            path: None,
        };
        let (requests, lines) = run(&input);
        assert_eq!(requests, vec![("a", "1".into()), ("b", "2".into())]);
        assert_eq!(lines[1], ("2".to_string(), "2.0.0".to_string()));
    }
}
