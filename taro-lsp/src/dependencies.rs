//! Package dependencies: the SDK's `taro` resolves them from the lockfile and
//! installed sources only, and each is checked once and frozen, like std.

use std::{
    cell::Cell,
    collections::BTreeMap,
    ffi::OsStr,
    io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    rc::Rc,
    sync::Arc,
};

use compiler::{
    PackageIndex,
    compile::{
        Compiler,
        config::{Config, PackageKind, StdMode},
        context::{CompilerArenas, CompilerContext, CompilerStore, Gcx},
        frozen_dependencies::FrozenDependency,
        source::{DiskSources, EntryKind, SourceProvider},
        target_facts::TargetFacts,
    },
    constants::{
        FILE_EXTENSION, LANGUAGE_HOME, LOCK_FILE, MANIFEST_FILE, SOURCE_DIRECTORY, STD_PREFIX,
    },
    diagnostics::DiagCtx,
    package::{lockfile, utils::get_package_name},
};
use ecow::EcoString;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use crate::{sdk::Sdk, standard_library::Prepared};

/// The `taro package graph` output version this server reads.
const GRAPH_VERSION: u32 = 1;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct GraphPackage {
    pub name: String,
    pub label: String,
    pub identifier: String,
    pub src: PathBuf,
    pub kind: PackageKind,
    pub no_std_prelude: bool,
    pub path_source: bool,
    pub dependencies: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct GraphFile {
    version: u32,
    packages: Vec<GraphPackage>,
}

/// A project's resolved packages.
pub struct Graph {
    /// In dependency order.
    pub dependencies: Vec<GraphPackage>,
    pub root: GraphPackage,
}

impl Graph {
    fn parse(text: &[u8]) -> Result<Self, String> {
        let file: GraphFile = serde_json::from_slice(text)
            .map_err(|error| format!("cannot read the dependency graph from taro: {error}"))?;
        if file.version != GRAPH_VERSION {
            return Err(format!(
                "taro describes dependencies in format {}, but this language server reads {GRAPH_VERSION}; use the language server from the same SDK",
                file.version
            ));
        }
        let mut dependencies = file.packages;
        let root = dependencies
            .pop()
            .ok_or("taro described an empty dependency graph")?;
        Ok(Self { dependencies, root })
    }

    /// Labels for packages the graph holds several copies of.
    pub fn labels(&self) -> FxHashMap<EcoString, (EcoString, EcoString)> {
        self.dependencies
            .iter()
            .filter(|package| package.label != package.name)
            .map(|package| {
                (
                    package.identifier.as_str().into(),
                    (package.name.as_str().into(), package.label.as_str().into()),
                )
            })
            .collect()
    }
}

/// A checked dependency, ready to load into an analysis session.
pub struct Frozen {
    key: blake3::Hash,
    config: Config,
    snapshot: FrozenDependency,
    needs_rebuild: Cell<bool>,
}

impl Frozen {
    pub fn hydrate<'ctx>(&self, context: &'ctx CompilerContext<'ctx>) -> io::Result<()> {
        let config = context.store.arenas.configs.alloc(self.config.clone());
        self.snapshot
            .hydrate(Gcx::new(context, config))
            .map_err(|error| {
                self.needs_rebuild.set(true);
                io::Error::new(
                    error.kind(),
                    format!(
                        "cannot load the dependency '{}': {error}",
                        self.config.identifier
                    ),
                )
            })
    }
}

/// The files a graph was read from, as they were on disk.
#[derive(PartialEq, Eq)]
struct GraphInputs {
    manifest: Option<String>,
    lock: Option<String>,
}

impl GraphInputs {
    /// Reads regular files only: a FIFO would block the worker.
    fn read(root: &Path) -> io::Result<Self> {
        let read = |name| lockfile::read_text(&root.join(name)).map_err(io::Error::other);
        Ok(Self {
            manifest: read(MANIFEST_FILE)?,
            lock: read(LOCK_FILE)?,
        })
    }
}

#[derive(Default)]
pub struct DependencyCache {
    /// The last graph `taro` gave, or its error, until either file changes.
    graph: Option<(GraphInputs, Result<Arc<Graph>, String>)>,
    /// Dependencies in the order last prepared; each key covers every
    /// dependency before it, which its snapshot's package indices bind.
    frozen: Vec<Frozen>,
}

impl DependencyCache {
    /// Forgets the graph once files may have changed: a path dependency's
    /// manifest is not among the files it is keyed on.
    pub fn forget_graph(&mut self) {
        self.graph = None;
    }

    /// Forgets the checked dependencies after a failed analysis, such as a
    /// snapshot whose embedded inputs changed outside its sources.
    pub fn forget_checked(&mut self) {
        self.frozen.clear();
    }

    /// Hydration validates the assets actually embedded by each package.
    /// Rebuild the first rejected snapshot and everything compiled against it.
    pub fn discard_unloadable(&mut self) -> bool {
        if let Some(first) = self.frozen.iter().position(|dep| dep.needs_rebuild.get()) {
            self.frozen.truncate(first);
            return true;
        }
        false
    }

    /// The project's graph, as `taro` resolves it from the files on disk. It
    /// runs again only once `package.toml` or `package.lock` changes.
    pub fn graph(&mut self, sdk: &Sdk, root: &Path) -> io::Result<Arc<Graph>> {
        let inputs = GraphInputs::read(root)?;
        let current = match &self.graph {
            Some((read, graph)) if *read == inputs => graph.clone(),
            _ => {
                let graph = run_taro(sdk, root).map(Arc::new);
                self.graph = Some((inputs, graph.clone()));
                graph
            }
        };
        current.map_err(io::Error::other)
    }

    /// Checks and freezes each dependency of `graph` that changed since the
    /// last call, reusing the rest.
    pub fn prepare(
        &mut self,
        graph: &Graph,
        std: &Prepared,
        target: &TargetFacts,
        cancelled: impl Fn() -> bool + Clone + 'static,
    ) -> io::Result<&[Frozen]> {
        let mut key = blake3::Hasher::new();
        key.update(std.digest().as_bytes());
        key.update(&serde_json::to_vec(target).map_err(io::Error::other)?);
        for (position, package) in graph.dependencies.iter().enumerate() {
            key.update(&serde_json::to_vec(package).map_err(io::Error::other)?);
            if package.path_source {
                let digest = path_digest(&package.src).map_err(|error| {
                    io::Error::new(
                        error.kind(),
                        format!("cannot read the sources of '{}': {error}", package.label),
                    )
                })?;
                key.update(digest.as_bytes());
            }
            let current = key.finalize();
            key = blake3::Hasher::new();
            key.update(current.as_bytes());
            if self
                .frozen
                .get(position)
                .is_some_and(|frozen| frozen.key == current)
            {
                continue;
            }
            self.frozen.truncate(position);
            // As `taro check` requires.
            if !matches!(package.kind, PackageKind::Library | PackageKind::Both) {
                return Err(io::Error::other(format!(
                    "the dependency '{}' must be a library",
                    package.label
                )));
            }
            let config = dependency_config(package, position)?;
            let snapshot =
                freeze(&config, std, &self.frozen, target, cancelled.clone()).map_err(|error| {
                    io::Error::new(
                        error.kind(),
                        format!("cannot check the dependency '{}': {error}", package.label),
                    )
                })?;
            self.frozen.push(Frozen {
                key: current,
                config,
                snapshot,
                needs_rebuild: Cell::new(false),
            });
        }
        self.frozen.truncate(graph.dependencies.len());
        Ok(&self.frozen)
    }
}

/// The analysis settings of the dependency at `position` in dependency
/// order. std is package 0 and the root comes after every dependency.
fn dependency_config(package: &GraphPackage, position: usize) -> io::Result<Config> {
    let mut dependencies: FxHashMap<EcoString, String> = package
        .dependencies
        .iter()
        .map(|(alias, identifier)| (alias.as_str().into(), identifier.clone()))
        .collect();
    dependencies.insert(STD_PREFIX.into(), STD_PREFIX.into());
    Ok(Config {
        name: get_package_name(&package.name).map_err(io::Error::other)?,
        identifier: package.identifier.as_str().into(),
        src: package.src.clone(),
        dependencies,
        index: PackageIndex::new(position + 1),
        kind: package.kind,
        executable_out: None,
        no_std_prelude: package.no_std_prelude,
        is_script: false,
        profile: Default::default(),
        codegen: Default::default(),
        overflow_checks: true,
        debug: Default::default(),
        harness_mode: Default::default(),
        std_mode: StdMode::FullStd,
        is_std_provider: false,
        lint_warnings: false,
    })
}

/// The root's package index and dependencies, given its graph.
pub fn configure_root(config: &mut Config, graph: &Graph) {
    config.index = PackageIndex::new(graph.dependencies.len() + 1);
    config.dependencies.extend(
        graph
            .root
            .dependencies
            .iter()
            .map(|(alias, identifier)| (alias.as_str().into(), identifier.clone())),
    );
}

fn freeze(
    config: &Config,
    std: &Prepared,
    before: &[Frozen],
    target: &TargetFacts,
    cancelled: impl Fn() -> bool + 'static,
) -> io::Result<FrozenDependency> {
    let arenas = CompilerArenas::new();
    let diagnostics = Rc::new(DiagCtx::new(config.src.clone()).with_cancellation(cancelled));
    diagnostics.enable_recording();
    let store = CompilerStore::new_for_analysis(&arenas, config.src.join("target"), target.clone());
    let context = CompilerContext::new(diagnostics.clone(), store);
    std.hydrate(&context)?;
    for frozen in before {
        frozen.hydrate(&context)?;
    }
    Compiler::new(&context, config)
        .freeze_dependency()
        .map_err(
            |error| match diagnostics.take_recorded_diagnostics().into_iter().next() {
                Some(diagnostic) => {
                    io::Error::new(error.kind(), format!("{error}: {}", diagnostic.message))
                }
                None => error,
            },
        )
}

/// Fingerprint the manifest, module directories, and `.tr` source files.
/// The frozen snapshot checks its embedded assets separately on load.
fn path_digest(root: &Path) -> io::Result<String> {
    fn walk(root: &Path, directory: &Path, hasher: &mut blake3::Hasher) -> io::Result<()> {
        for entry in DiskSources.read_directory(directory)? {
            if matches!(entry.kind, EntryKind::File)
                && entry.path.extension() != Some(OsStr::new(FILE_EXTENSION))
            {
                continue;
            }
            let name = entry.path.strip_prefix(root).unwrap_or(&entry.path);
            let name = name.as_os_str().as_encoded_bytes();
            hasher.update(&(name.len() as u64).to_le_bytes());
            hasher.update(name);
            match entry.kind {
                EntryKind::Directory => {
                    hasher.update(b"directory");
                    walk(root, &entry.path, hasher)?;
                }
                EntryKind::File => {
                    hasher.update(b"file");
                    hasher.update(DiskSources.digest_file(&entry.path)?.as_bytes());
                }
            }
        }
        Ok(())
    }
    let mut hasher = blake3::Hasher::new();
    let manifest = lockfile::read_text(&root.join(MANIFEST_FILE))
        .map_err(io::Error::other)?
        .unwrap_or_default();
    hasher.update(&(manifest.len() as u64).to_le_bytes());
    hasher.update(manifest.as_bytes());
    walk(root, &root.join(SOURCE_DIRECTORY), &mut hasher)?;
    Ok(hasher.finalize().to_hex().to_string())
}

/// Runs the SDK's `taro package graph`, which never uses the network or
/// writes the lockfile, and reads its first error.
fn run_taro(sdk: &Sdk, root: &Path) -> Result<Graph, String> {
    let output = Command::new(&sdk.taro)
        .args(["package", "graph", "--path"])
        .arg(root)
        .env(LANGUAGE_HOME, &sdk.home)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot run '{}': {error}", sdk.taro.display()))?;
    if output.status.success() {
        return Graph::parse(&output.stdout);
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    Err(stderr
        .lines()
        .find_map(|line| line.strip_prefix("error: "))
        .map(str::to_owned)
        .unwrap_or_else(|| {
            format!(
                "taro could not resolve the dependencies ({})",
                output.status
            )
        }))
}

#[cfg(test)]
mod tests {
    use super::Graph;

    #[test]
    fn graphs_name_the_root_last_and_reject_other_formats() {
        let package = |name: &str| {
            serde_json::json!({
                "name": name, "label": name, "identifier": format!("{name}-0"),
                "src": "/src", "kind": "library", "no_std_prelude": false,
                "path_source": false, "dependencies": {},
            })
        };
        let text = |version: u32| {
            serde_json::to_vec(&serde_json::json!({
                "version": version,
                "packages": [package("github.com/acme/dep"), package("github.com/acme/app")],
            }))
            .unwrap()
        };
        let graph = Graph::parse(&text(1)).unwrap();
        assert_eq!(graph.root.name, "github.com/acme/app");
        assert_eq!(graph.dependencies.len(), 1);
        let error = Graph::parse(&text(2)).err().unwrap();
        assert!(error.contains("format 2"), "{error}");
    }

    #[cfg(unix)]
    #[test]
    fn graph_inputs_and_path_digests_follow_what_taro_reads() {
        let root = std::env::temp_dir().join(format!("taro-lsp-graph-{}", std::process::id()));
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join("package.toml"), "[package]\n").unwrap();
        std::fs::write(root.join("src/lib.tr"), "func f() {}\n").unwrap();
        let before = super::path_digest(&root).unwrap();
        // The compiler skips symlinks, so the digest does too.
        std::os::unix::fs::symlink("/nonexistent", root.join("src/link.tr")).unwrap();
        assert_eq!(super::path_digest(&root).unwrap(), before);
        // Non-source files contribute neither their names nor their contents.
        let notes = root.join("src/notes.txt");
        std::fs::write(&notes, "notes").unwrap();
        std::fs::set_permissions(&notes, std::os::unix::fs::PermissionsExt::from_mode(0o000))
            .unwrap();
        assert_eq!(super::path_digest(&root).unwrap(), before);
        // Directories are modules regardless of their extension.
        let module = root.join("src/nested.txt");
        std::fs::create_dir(&module).unwrap();
        let with_module = super::path_digest(&root).unwrap();
        assert_ne!(with_module, before);
        std::fs::write(module.join("child.tr"), "func child() {}\n").unwrap();
        assert_ne!(super::path_digest(&root).unwrap(), with_module);
        std::fs::remove_dir_all(module).unwrap();
        std::fs::write(root.join("src/lib.tr"), "func g() {}\n").unwrap();
        assert_ne!(super::path_digest(&root).unwrap(), before);

        // A FIFO lockfile is refused rather than read, which would block.
        let fifo = root.join("package.lock");
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .unwrap()
                .success()
        );
        let read = root.clone();
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = sender.send(super::GraphInputs::read(&read).is_err());
        });
        assert!(
            receiver
                .recv_timeout(std::time::Duration::from_secs(10))
                .expect("reading graph inputs must not block on a FIFO")
        );
        std::fs::remove_file(&fifo).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
    }
}
