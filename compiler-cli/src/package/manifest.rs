pub use compiler::package::manifest::{
    Manifest, NormalizedManifest, PackageIdentifier, RefSpec, SourceSpec, UnresolvedDependency,
    read_declared,
};

use crate::package::utils::{cache_home, get_package_name};
use compiler::{compile::config::PackageKind, constants::PACKAGE_SOURCE};
use ecow::EcoString;
use petgraph::{graph::NodeIndex, visit::EdgeRef};
use rustc_hash::FxHashMap;
use std::{hash::Hash, os::unix::ffi::OsStrExt, path::PathBuf};

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct ResolvedPackage {
    pub package: PackageIdentifier,
    pub source: ResolvedSource,
    pub kind: PackageKind,
    pub no_std_prelude: bool,
}

impl ResolvedPackage {
    pub fn path(&self) -> Result<PathBuf, String> {
        match &self.source {
            ResolvedSource::Path { abs } => Ok(abs.clone()),
            ResolvedSource::Git { revision, .. } => installed_path(&self.package.0, *revision),
        }
    }

    pub fn unique_identifier(&self) -> Result<EcoString, String> {
        let name = get_package_name(&self.package.0)?;
        let mut hasher = blake3::Hasher::new();
        match &self.source {
            ResolvedSource::Path { abs } => {
                hasher.update(abs.as_os_str().as_bytes());
            }
            ResolvedSource::Git { url, revision, .. } => {
                hasher.update(url.as_bytes());
                hasher.update(revision.as_bytes());
            }
        };

        let hash = hasher.finalize().to_string();
        let short = hash.get(0..8).unwrap_or(hash.as_str());
        Ok(format!("{}-{}", name, short).into())
    }
}

/// Where the installed sources of `package` at `revision` live.
pub fn installed_path(package: &str, revision: git2::Oid) -> Result<PathBuf, String> {
    Ok(cache_home()?
        .join(PACKAGE_SOURCE)
        .join(format!("{package}-{revision}")))
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum ResolvedSource {
    Path {
        abs: PathBuf,
    },
    Git {
        /// The URL the revision is fetched from.
        url: EcoString,
        revision: git2::Oid,
        /// The tag the revision was selected through, if any.
        tag: Option<EcoString>,
        /// Selected through the package index, which vouches for the
        /// revision and its tree hash.
        indexed: bool,
        requests: Vec<EcoString>,
    },
}

pub type DependencyGraph = petgraph::stable_graph::StableDiGraph<ResolvedPackage, EcoString>;

pub struct ValidatedDependencyGraph {
    pub(super) graph: DependencyGraph,
    pub(super) ordered: Vec<NodeIndex>,
}

impl ValidatedDependencyGraph {
    /// Dependencies precede their consumers; the root is always last.
    pub fn ordered_packages(
        &self,
    ) -> impl DoubleEndedIterator<Item = (NodeIndex, &ResolvedPackage)> + ExactSizeIterator {
        self.ordered
            .iter()
            .map(|&index| (index, &self.graph[index]))
    }

    pub fn dependencies_for(
        &self,
        package: NodeIndex,
    ) -> Result<FxHashMap<EcoString, String>, String> {
        self.graph
            .edges_directed(package, petgraph::Direction::Incoming)
            .map(|edge| {
                Ok((
                    edge.weight().clone(),
                    self.graph[edge.source()].unique_identifier()?.into(),
                ))
            })
            .collect()
    }
}
