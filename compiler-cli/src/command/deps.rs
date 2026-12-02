//! `taro add`, `taro remove` and `taro update`, which edit the project in the
//! current directory.

use crate::{AddArgs, RemoveArgs, UpdateArgs, package::deps};
use compiler::error::{CompileResult, ReportedError};
use std::path::Path;

pub fn add(arguments: AddArgs) -> CompileResult<()> {
    refuse_locked(arguments.locked, "add")?;
    let addition = deps::Addition {
        spec: arguments.package,
        alias: arguments.alias,
        path: arguments.path,
        git: arguments.git,
        tag: arguments.tag,
        branch: arguments.branch,
        commit: arguments.commit,
        force: arguments.force,
    };
    print(deps::add(Path::new("."), &addition)?);
    Ok(())
}

pub fn remove(arguments: RemoveArgs) -> CompileResult<()> {
    refuse_locked(arguments.locked, "remove")?;
    print(deps::remove(Path::new("."), &arguments.package)?);
    Ok(())
}

pub fn update(arguments: UpdateArgs) -> CompileResult<()> {
    refuse_locked(arguments.locked, "update")?;
    let lines = deps::update(Path::new("."), &arguments.packages)?;
    if lines.is_empty() {
        println!("Dependencies are up to date");
    }
    print(lines);
    Ok(())
}

fn refuse_locked(locked: bool, command: &str) -> CompileResult<()> {
    if locked {
        eprintln!("error: `taro {command}` changes package.lock, which --locked forbids");
        return Err(ReportedError);
    }
    Ok(())
}

fn print(lines: Vec<String>) {
    for line in lines {
        println!("{line}");
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn locked_refuses_every_command() {
        assert!(super::refuse_locked(true, "add").is_err());
        assert!(super::refuse_locked(false, "add").is_ok());
    }
}
