//! The locked dependency graph, as the language server reads it from
//! `taro package graph`.

use std::{collections::BTreeMap, path::PathBuf};

use compiler::{compile::config::PackageKind, error::ReportedError};
use serde::Serialize;

use super::{
    manifest::{ResolvedSource, ValidatedDependencyGraph},
    sync::{SyncOptions, sync_dependencies},
};

/// Bumped whenever a field changes meaning; the language server refuses
/// other versions.
pub const GRAPH_VERSION: u32 = 1;

#[derive(Debug, Serialize)]
pub struct Graph {
    pub version: u32,
    /// Dependencies precede their consumers; the root is last.
    pub packages: Vec<Package>,
}

#[derive(Debug, Serialize)]
pub struct Package {
    /// The package name, such as `github.com/acme/http`.
    pub name: String,
    /// How messages name it: with its version when the graph holds several
    /// copies of it.
    pub label: String,
    /// The identifier the compiler knows it by.
    pub identifier: String,
    /// Its canonical source directory.
    pub src: PathBuf,
    pub kind: PackageKind,
    pub no_std_prelude: bool,
    /// Installed Git sources never change; path sources may.
    pub path_source: bool,
    /// Its dependencies' identifiers, by alias.
    pub dependencies: BTreeMap<String, String>,
}

/// Resolves the project at `root` from its lockfile and installed sources
/// only, as a locked build would, without the network.
pub fn locked(root: PathBuf) -> Result<Graph, ReportedError> {
    let options = SyncOptions {
        locked: true,
        offline: true,
        ..SyncOptions::default()
    };
    let graph = sync_dependencies(root, options)?;
    describe(&graph).map_err(|error| {
        eprintln!("error: {error}");
        ReportedError
    })
}

pub fn describe(graph: &ValidatedDependencyGraph) -> Result<Graph, String> {
    let packages = graph
        .ordered_packages()
        .map(|(node, package)| {
            let src = package.path()?;
            let src = src.canonicalize().map_err(|e| {
                format!(
                    "cannot find the sources of '{}' at '{}': {e}",
                    package.package.0,
                    src.display()
                )
            })?;
            Ok(Package {
                name: package.package.0.to_string(),
                label: graph.display_name(package),
                identifier: package.unique_identifier()?.to_string(),
                src,
                kind: package.kind,
                no_std_prelude: package.no_std_prelude,
                path_source: matches!(package.source, ResolvedSource::Path { .. }),
                dependencies: graph
                    .dependencies_for(node)?
                    .into_iter()
                    .map(|(alias, identifier)| (alias.to_string(), identifier))
                    .collect(),
            })
        })
        .collect::<Result<_, String>>()?;
    Ok(Graph {
        version: GRAPH_VERSION,
        packages,
    })
}
