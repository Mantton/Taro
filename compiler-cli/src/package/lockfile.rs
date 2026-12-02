#[cfg(test)]
pub use compiler::package::lockfile::load;
pub use compiler::package::lockfile::{
    LoadError, LockEdge, LockFile, LockPackage, LockSourceType, encode, equivalent,
    lock_relative_path, node_from_git, node_from_path, parse, read_text, replaced_file, stage,
    write,
};

use crate::package::manifest::{ResolvedPackage, ResolvedSource};
use std::path::Path;

/// `lock_dir` is the directory holding the lockfile, i.e. the root package.
pub fn node_from_resolved(package: &ResolvedPackage, lock_dir: &Path) -> Result<String, String> {
    match &package.source {
        ResolvedSource::Path { abs } => Ok(node_from_path(
            &package.package.0,
            &lock_relative_path(lock_dir, abs),
        )),
        ResolvedSource::Git { url, revision, .. } => Ok(node_from_git(
            &package.package.0,
            url,
            &revision.to_string(),
        )),
    }
}
