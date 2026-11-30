//! The `taro-index-sync` command line, as the index's workflows call it.

#[path = "../../test_support.rs"]
#[allow(dead_code)]
mod test_support;

use std::process::Command;
use test_support::TempDir;

fn bot() -> Command {
    Command::new(env!("CARGO_BIN_EXE_taro-index-sync"))
}

#[test]
fn usage_errors_exit_2() {
    let output = bot().arg("sync").output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    let output = bot()
        .args(["check", "--index", ".", "--bogus", "x"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
}

#[test]
fn syncs_print_a_json_report_and_unreachable_repositories_are_transient() {
    let workspace = TempDir::new("bot-cli");
    let index = workspace.join("index");
    std::fs::create_dir_all(&index).unwrap();
    let empty = workspace.join("empty.git");
    git2::Repository::init_bare(&empty).unwrap();
    let sync = |url: &std::path::Path, tags: &str| {
        let listing = workspace.join("tags.json");
        std::fs::write(&listing, tags).unwrap();
        bot()
            .args(["sync", "--index"])
            .arg(&index)
            .args([
                "--package",
                "github.com/example/dep",
                "--repo-id",
                "7",
                "--repo-name",
                "example/dep",
                "--url",
            ])
            .arg(url)
            .arg("--tags")
            .arg(&listing)
            .output()
            .unwrap()
    };

    let output = sync(&empty, "{}");
    assert_eq!(output.status.code(), Some(0));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["outcome"], "rejected");
    assert!(report["messages"].as_array().is_some_and(|m| !m.is_empty()));

    // A listed release the URL cannot serve is transient.
    let release = format!(r#"{{"v1.0.0": "{}", "yank/v0.1.0": null}}"#, "1".repeat(40));
    let output = sync(&workspace.join("missing.git"), &release);
    assert_eq!(output.status.code(), Some(75), "{output:?}");
    assert!(!output.stderr.is_empty());
}

#[test]
fn checks_exit_1_with_problems() {
    let workspace = TempDir::new("bot-cli-check");
    let repo = git2::Repository::init(&*workspace).unwrap();
    let dir = workspace.join("github.com/example");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Bad.json"), "{}\n").unwrap();
    let mut index = repo.index().unwrap();
    index
        .add_all(["*"], git2::IndexAddOption::DEFAULT, None)
        .unwrap();
    let tree = repo.find_tree(index.write_tree().unwrap()).unwrap();
    let signature = git2::Signature::now("Taro Test", "taro@example.com").unwrap();
    repo.commit(Some("HEAD"), &signature, &signature, "bad", &tree, &[])
        .unwrap();
    let output = bot()
        .args(["check", "--index"])
        .arg(&*workspace)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stdout).contains("Bad.json"));
}
