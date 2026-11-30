//! The package index's sync bot, run by the index repository's workflows.
//!
//! ```text
//! taro-index-sync sync --index <dir> --package <name> --repo-id <id> --repo-name <owner/repo> --tags <file> [--url <git url>]
//! taro-index-sync block --index <dir> --package <name>
//! taro-index-sync check --index <dir> [--head <commit>] [--base <commit>] [--unchanged]
//! ```
//!
//! `sync` prints one JSON object, `{"outcome": "changed" | "noop" | "rejected",
//! "messages": [...]}`, and exits 0; a failure worth retrying exits 75 with
//! the reason on stderr. `--tags` names a JSON object of the repository's
//! complete tag listing, fetched by repository ID: each tag name maps to the
//! commit it peels to, or null when it points at anything else. It alone
//! decides the releases and yanks. `check` prints each problem and exits 1 if any;
//! `--unchanged` also requires package files to equal the base's, for pull
//! requests.

use std::{collections::HashMap, path::PathBuf, process::ExitCode};
use taro_package::sync::{self, GitHubRepo, Limits, Policy};

const USAGE: &str = "usage:
  taro-index-sync sync --index <dir> --package <name> --repo-id <id> --repo-name <owner/repo> --tags <file> [--url <git url>]
  taro-index-sync block --index <dir> --package <name>
  taro-index-sync check --index <dir> [--head <commit>] [--base <commit>] [--unchanged]";
const TRANSIENT: u8 = 75;

fn main() -> ExitCode {
    // Bound a stalled connection, which no download callback sees. Set
    // before libgit2 is used anywhere else.
    // SAFETY: no other thread exists yet.
    unsafe {
        let _ = git2::opts::set_server_connect_timeout_in_milliseconds(30_000);
        let _ = git2::opts::set_server_timeout_in_milliseconds(30_000);
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((command, rest)) = args.split_first() else {
        return usage("missing a command");
    };
    let mut flags = HashMap::new();
    let mut unchanged = false;
    let mut rest = rest.iter();
    while let Some(flag) = rest.next() {
        let Some(name) = flag.strip_prefix("--") else {
            return usage(&format!("unexpected argument '{flag}'"));
        };
        if name == "unchanged" && command == "check" {
            unchanged = true;
            continue;
        }
        let Some(value) = rest.next() else {
            return usage(&format!("--{name} needs a value"));
        };
        flags.insert(name.to_string(), value.clone());
    }
    let take = |flags: &mut HashMap<String, String>, name: &str| flags.remove(name);
    let index = match take(&mut flags, "index") {
        Some(index) => PathBuf::from(index),
        None => return usage("--index is required"),
    };
    match command.as_str() {
        "sync" => {
            let (Some(package), Some(id), Some(full_name), Some(tags)) = (
                take(&mut flags, "package"),
                take(&mut flags, "repo-id"),
                take(&mut flags, "repo-name"),
                take(&mut flags, "tags"),
            ) else {
                return usage("sync needs --package, --repo-id, --repo-name and --tags");
            };
            let Ok(id) = id.parse() else {
                return usage("--repo-id must be a number");
            };
            let tags = match read_tags(&tags) {
                Ok(tags) => tags,
                Err(e) => return usage(&e),
            };
            let url = take(&mut flags, "url").unwrap_or_else(|| format!("https://{package}.git"));
            if let Some(extra) = flags.keys().next() {
                return usage(&format!("unknown flag --{extra}"));
            }
            let repo = GitHubRepo { id, full_name };
            report(sync::sync_package(&index, &package, &repo, &url, &tags, Limits::default()))
        }
        "block" => {
            let Some(package) = take(&mut flags, "package") else {
                return usage("block needs --package");
            };
            if let Some(extra) = flags.keys().next() {
                return usage(&format!("unknown flag --{extra}"));
            }
            report(sync::block_package(&index, &package))
        }
        "check" => {
            let base = take(&mut flags, "base");
            let head = take(&mut flags, "head").unwrap_or_else(|| "HEAD".to_string());
            if let Some(extra) = flags.keys().next() {
                return usage(&format!("unknown flag --{extra}"));
            }
            let policy = if unchanged {
                Policy::Unchanged
            } else {
                Policy::AppendOnly
            };
            match sync::check_index_at(&index, &head, base.as_deref(), policy) {
                Ok(problems) if problems.is_empty() => ExitCode::SUCCESS,
                Ok(problems) => {
                    for problem in problems {
                        println!("{problem}");
                    }
                    ExitCode::FAILURE
                }
                Err(e) => {
                    eprintln!("{e}");
                    ExitCode::from(2)
                }
            }
        }
        other => usage(&format!("unknown command '{other}'")),
    }
}

/// Reads `--tags`: a JSON object from tag name to peeled commit or null.
fn read_tags(path: &str) -> Result<sync::Tags, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let tags: std::collections::BTreeMap<String, Option<String>> =
        serde_json::from_str(&text).map_err(|e| format!("{path} is not a JSON object: {e}"))?;
    tags.into_iter()
        .map(|(tag, commit)| {
            let Some(commit) = commit else {
                return Ok((tag, None));
            };
            let oid = git2::Oid::from_str(&commit)
                .ok()
                .filter(|_| commit.len() == 40)
                .ok_or_else(|| format!("{path}: '{commit}' is not a commit ID"))?;
            Ok((tag, Some(oid)))
        })
        .collect()
}

/// Prints a report as JSON, or exits 75 for a transient failure.
fn report(result: Result<sync::Report, sync::Transient>) -> ExitCode {
    match result {
        Ok(report) => {
            let json = serde_json::json!({
                "outcome": report.outcome.as_str(),
                "messages": report.messages,
            });
            println!("{json}");
            ExitCode::SUCCESS
        }
        Err(sync::Transient(reason)) => {
            eprintln!("{reason}");
            ExitCode::from(TRANSIENT)
        }
    }
}

fn usage(problem: &str) -> ExitCode {
    eprintln!("error: {problem}\n{USAGE}");
    ExitCode::from(2)
}
