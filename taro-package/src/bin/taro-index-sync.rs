//! The package index's sync bot, run by the index repository's workflows.
//!
//! ```text
//! taro-index-sync sync --index <dir> --package <name> --repo-id <id> --repo-name <owner/repo> [--url <git url>]
//! taro-index-sync check --index <dir> [--base <commit>]
//! ```
//!
//! `sync` prints one JSON object, `{"outcome": "changed" | "noop" | "rejected",
//! "messages": [...]}`, and exits 0; a failure worth retrying exits 75 with
//! the reason on stderr. `check` prints each problem and exits 1 if any.

use std::{collections::HashMap, path::PathBuf, process::ExitCode};
use taro_package::sync::{self, GitHubRepo};

const USAGE: &str = "usage:
  taro-index-sync sync --index <dir> --package <name> --repo-id <id> --repo-name <owner/repo> [--url <git url>]
  taro-index-sync check --index <dir> [--base <commit>]";
const TRANSIENT: u8 = 75;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((command, rest)) = args.split_first() else {
        return usage("missing a command");
    };
    let mut flags = HashMap::new();
    let mut rest = rest.iter();
    while let Some(flag) = rest.next() {
        let Some(name) = flag.strip_prefix("--") else {
            return usage(&format!("unexpected argument '{flag}'"));
        };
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
            let (Some(package), Some(id), Some(full_name)) = (
                take(&mut flags, "package"),
                take(&mut flags, "repo-id"),
                take(&mut flags, "repo-name"),
            ) else {
                return usage("sync needs --package, --repo-id and --repo-name");
            };
            let Ok(id) = id.parse() else {
                return usage("--repo-id must be a number");
            };
            let url = take(&mut flags, "url").unwrap_or_else(|| format!("https://{package}.git"));
            if let Some(extra) = flags.keys().next() {
                return usage(&format!("unknown flag --{extra}"));
            }
            let repo = GitHubRepo { id, full_name };
            match sync::sync_package(&index, &package, &repo, &url) {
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
        "check" => {
            let base = take(&mut flags, "base");
            if let Some(extra) = flags.keys().next() {
                return usage(&format!("unknown flag --{extra}"));
            }
            match sync::check_index(&index, base.as_deref()) {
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

fn usage(problem: &str) -> ExitCode {
    eprintln!("error: {problem}\n{USAGE}");
    ExitCode::from(2)
}
