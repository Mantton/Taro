use super::toolchain;
use super::utils::{get_package_name, normalize_module_path};
use crate::compile::{config::PackageKind, source::SourceProvider};
use ecow::EcoString;
use rustc_hash::FxHashMap;
use serde::Deserialize;
use std::hash::Hash;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Debug, Clone, Eq, PartialEq, Hash, PartialOrd, Ord)]
pub struct PackageIdentifier(pub EcoString);

#[derive(Deserialize, Debug, Clone)]
pub struct Manifest {
    pub package: Metadata,
    pub require: Option<DependencyMap>,
}

impl Manifest {
    pub fn parse(path: &Path, sources: &dyn SourceProvider) -> Result<Manifest, String> {
        let content = sources
            .read_text(path)
            .map_err(|e| format!("failed to read manifest file {:?}, {}", path, e))?;
        let manifest = toml::from_str::<Manifest>(content.text())
            .map_err(|e| format!("failed to parse manifest file {:?}, {}", path, e))?;
        Ok(manifest)
    }
}

#[derive(Deserialize, Debug, Clone)]
pub struct Metadata {
    pub name: EcoString,
    /// The release this source is, matching its tag. Optional until the
    /// package is published.
    #[serde(default)]
    pub version: Option<semver::Version>,
    /// The Taro version the package was written for. A missing value means
    /// `toolchain::UNDECLARED`.
    #[serde(default)]
    pub taro: Option<semver::Version>,
    #[serde(default)]
    pub kind: PackageKind,
    #[serde(default)]
    pub no_std_prelude: bool,
}

pub type DependencyMap = FxHashMap<String, ManifestDependency>;

#[derive(Deserialize, Debug, Clone)]
#[serde(untagged)]
pub enum ManifestDependency {
    Simple(semver::VersionReq),
    Detailed {
        version: Option<semver::VersionReq>,
        tag: Option<EcoString>,
        branch: Option<EcoString>,
        commit: Option<EcoString>,
        path: Option<PathBuf>,
        alias: Option<EcoString>,
        git: Option<EcoString>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RefSpec {
    Commit(EcoString),
    Tag(EcoString),
    Branch(EcoString),
    Version(semver::VersionReq),
    DefaultBranch,
}

impl RefSpec {
    pub fn request_string(&self) -> EcoString {
        match self {
            RefSpec::Commit(revision) => format!("commit:{}", revision).into(),
            RefSpec::Tag(tag) => format!("tag:{}", tag).into(),
            RefSpec::Branch(branch) => format!("branch:{}", branch).into(),
            RefSpec::Version(version_req) => format!("version:{}", version_req).into(),
            RefSpec::DefaultBranch => "default-branch".into(),
        }
    }

    pub fn is_mutable(&self) -> bool {
        matches!(
            self,
            RefSpec::Branch(_) | RefSpec::DefaultBranch | RefSpec::Version(_)
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SourceSpec {
    Path {
        abs: PathBuf,
    },
    Git {
        /// Where to fetch from instead of the URL the name implies. Only the
        /// root manifest may set it; it never changes which commit is chosen.
        transport: Option<EcoString>,
        refspec: RefSpec,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnresolvedDependency {
    pub package: PackageIdentifier,
    pub source: SourceSpec,
}

impl ManifestDependency {
    pub fn spec_with_base(
        &self,
        package: &str,
        base_url: &Path,
        sources: &dyn SourceProvider,
    ) -> Result<(EcoString, UnresolvedDependency), String> {
        let package = EcoString::from(normalize_module_path(package)?);
        let (source, alias) = match self {
            ManifestDependency::Simple(version_req) => (
                SourceSpec::Git {
                    transport: None,
                    refspec: RefSpec::Version(version_req.clone()),
                },
                None,
            ),
            ManifestDependency::Detailed {
                version,
                tag,
                branch,
                commit,
                path,
                alias,
                git,
            } => {
                let has_gitish = git.is_some()
                    || tag.is_some()
                    || branch.is_some()
                    || commit.is_some()
                    || version.is_some();
                if path.is_some() && has_gitish {
                    return Err(format!(
                        "`path` cannot be combined with git fields for `{package}`"
                    ));
                }
                if commit.is_some() && (tag.is_some() || branch.is_some()) {
                    return Err(format!(
                        "`commit` cannot be combined with `tag` or `branch` for `{package}`"
                    ));
                }
                if tag.is_some() && branch.is_some() {
                    return Err(format!(
                        "`tag` cannot be combined with `branch` for `{package}`"
                    ));
                }
                let selector_count = version.is_some() as usize
                    + tag.is_some() as usize
                    + branch.is_some() as usize
                    + commit.is_some() as usize;
                if selector_count > 1 {
                    return Err(format!(
                        "`version`, `tag`, `branch`, and `commit` are mutually exclusive for `{package}`"
                    ));
                }

                if let Some(p) = path.clone() {
                    let path = base_url.join(p);
                    let abs = sources
                        .resolve(&path)
                        .map_err(|e| format!("failed to canonicalize {}: {e}", path.display()))?;
                    (SourceSpec::Path { abs }, alias.clone())
                } else {
                    let transport = git.as_ref().map(|url| EcoString::from(url.trim()));
                    if transport.as_ref().is_some_and(|url| url.is_empty()) {
                        return Err(format!("`git` is empty for `{package}`"));
                    }
                    if let Some(url) = &transport {
                        check_transport(url).map_err(|e| format!("`git` for `{package}` {e}"))?;
                    }
                    let refspec = if let Some(c) = commit.clone() {
                        let c = c.trim().to_ascii_lowercase();
                        if c.len() != 40 || !c.chars().all(|c| c.is_ascii_hexdigit()) {
                            return Err(format!(
                                "`commit` for `{package}` must be a full 40-character SHA"
                            ));
                        }
                        RefSpec::Commit(c.into())
                    } else if let Some(t) = tag.clone() {
                        RefSpec::Tag(t)
                    } else if let Some(b) = branch.clone() {
                        RefSpec::Branch(b)
                    } else if let Some(version) = version {
                        RefSpec::Version(version.clone())
                    } else {
                        RefSpec::DefaultBranch
                    };
                    (SourceSpec::Git { transport, refspec }, alias.clone())
                }
            }
        };

        let dep = UnresolvedDependency {
            package: PackageIdentifier(package.clone()),
            source,
        };

        let name = if let Some(alias) = alias {
            alias
        } else {
            get_package_name(&package)?
        };

        Ok((name, dep))
    }
}

#[derive(Debug, Clone)]
pub struct NormalizedManifest {
    pub path: PackageIdentifier,
    pub version: Option<semver::Version>,
    pub taro: Option<semver::Version>,
    pub dependencies: FxHashMap<EcoString, UnresolvedDependency>,
    pub kind: PackageKind,
    pub no_std_prelude: bool,
}

impl Manifest {
    pub fn normalize(
        &self,
        base_url: &Path,
        sources: &dyn SourceProvider,
    ) -> Result<NormalizedManifest, String> {
        let name = normalize_module_path(&self.package.name)?;
        let root_package_name = get_package_name(&name)?;
        let mut errs: Vec<String> = Vec::new();
        let mut out = FxHashMap::default();
        let mut required = FxHashMap::<PackageIdentifier, &str>::default();
        if let Some(taro) = &self.package.taro
            && let Err(e) = toolchain::validate(taro)
        {
            errs.push(e);
        }

        for (dep_key, dep) in self.require.iter().flatten() {
            let key = match normalize_module_path(dep_key) {
                Ok(k) => PackageIdentifier(EcoString::from(k)),
                Err(e) => {
                    errs.push(format!("dependency `{dep_key}`: {e}"));
                    continue;
                }
            };

            if key.0 == crate::constants::STD_PACKAGE_PATH {
                errs.push(format!(
                    "dependency `{dep_key}`: the standard library comes with Taro; remove this requirement"
                ));
                continue;
            }

            match dep.spec_with_base(&key.0, base_url, sources) {
                Ok((alias, mut spec)) => {
                    spec.package = key.clone();
                    if let Some(other) = required.insert(key.clone(), dep_key.as_str()) {
                        errs.push(format!(
                            "`{other}` and `{}` both require the package '{}'",
                            dep_key, key.0
                        ));
                        continue;
                    }
                    if let Err(e) = check_alias(&alias) {
                        errs.push(format!("dependency `{}`: {e}", spec.package.0));
                        continue;
                    }
                    if out.contains_key(&alias) {
                        return Err(format!("multiple dependencies with name/alias '{}'", alias));
                    } else if alias == root_package_name {
                        errs.push(format!(
                            "dependency `{}`: cannot have alias/name matching that of package",
                            spec.package.0,
                        ));
                    }
                    out.insert(alias, spec);
                }
                Err(e) => errs.push(format!("`{key:?}`: {e}")),
            }
        }

        if errs.is_empty() {
            Ok(NormalizedManifest {
                path: PackageIdentifier(name.into()),
                version: self.package.version.clone(),
                taro: self.package.taro.clone(),
                dependencies: out,
                kind: self.package.kind,
                no_std_prelude: self.package.no_std_prelude,
            })
        } else {
            Err(errs.join("\n"))
        }
    }
}

/// A `git` URL may name a user but never carries a secret: a password,
/// token or query would be printed in messages and stored in the lockfile.
pub fn check_transport(url: &str) -> Result<(), String> {
    // Local paths and `user@host:path` are not URLs: `?` and `#` are ordinary
    // characters there.
    let Some((scheme, rest)) = url.split_once("://") else {
        return Ok(());
    };
    if scheme.eq_ignore_ascii_case("file") {
        return Ok(());
    }
    if rest.contains(['?', '#']) {
        return Err("cannot have a query or fragment".into());
    }
    let authority = rest.split('/').next().unwrap_or(rest);
    if authority.rsplit_once('@').is_some_and(|(user, _)| user.contains(':')) {
        return Err(
            "cannot contain a password or token; configure a Git credential helper instead".into(),
        );
    }
    Ok(())
}

/// What a manifest says about itself, read without the rest of it, which a
/// newer Taro may have written in a form this one cannot read.
#[derive(Debug, Default, PartialEq)]
pub struct Declared {
    pub name: Option<EcoString>,
    /// The validated `taro` field; `None` when it is missing.
    pub taro: Option<semver::Version>,
}

/// Reads [`Declared`] from manifest text. A `taro` field that is present but
/// not a valid version is an error, never a missing one.
pub fn read_declared(text: &str) -> Result<Declared, String> {
    let table: toml::Table = toml::from_str(text).map_err(|e| e.to_string())?;
    let Some(package) = table.get("package").and_then(toml::Value::as_table) else {
        return Ok(Declared::default());
    };
    let name = package.get("name").and_then(toml::Value::as_str).map(EcoString::from);
    let taro = match package.get("taro") {
        None => None,
        Some(toml::Value::String(text)) => {
            let taro = semver::Version::parse(text)
                .map_err(|e| format!("`taro = \"{text}\"` is not a version: {e}"))?;
            toolchain::validate(&taro)?;
            Some(taro)
        }
        Some(_) => return Err("`taro` must be a version string such as \"0.1.0\"".into()),
    };
    Ok(Declared { name, taro })
}

/// The alias code uses for `package` when its manifest names none: the last
/// name segment when that is a valid alias, otherwise that segment with `-`
/// and `.` replaced by `_` (`taro-is-even` becomes `taro_is_even`), with a
/// leading `_` when that is still a keyword or starts with a digit (`_func`,
/// `_2fa`).
pub fn import_alias(package: &str) -> Result<EcoString, String> {
    let package = normalize_module_path(package)?;
    let package = package.as_str();
    let default = get_package_name(package)?;
    if check_alias(&default).is_ok() {
        return Ok(default);
    }
    let derived = default.as_str().replace(['-', '.'], "_");
    [derived.clone(), format!("_{derived}")]
        .into_iter()
        .map(EcoString::from)
        .find(|alias| check_alias(alias).is_ok())
        .ok_or_else(|| format!("'{package}' needs an explicit alias; `{default}` is not a valid one"))
}

/// The rules every dependency alias follows: it must be usable as a name in
/// code, and `std` is the standard library's.
pub fn check_alias(alias: &str) -> Result<(), String> {
    if alias == "std" {
        return Err("the alias `std` is reserved for the standard library".into());
    }
    if !crate::parse::lexer::is_plain_identifier(alias) {
        return Err(format!(
            "`{alias}` is not a valid alias: aliases are identifiers that are not keywords; \
             set one with `alias = \"...\"`"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::Manifest;
    use std::path::Path;

    fn normalize_manifest(source: &str) -> Result<super::NormalizedManifest, String> {
        let manifest = toml::from_str::<Manifest>(source).expect("manifest");
        manifest.normalize(
            Path::new("/manifest-test"),
            &crate::compile::source::DiskSources,
        )
    }

    #[test]
    fn rejects_package_ids_with_extra_path_segments() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/example/root/subpkg\"\nkind = \"library\"\n",
        )
        .expect_err("extra package path should fail");

        assert!(err.contains("host/owner/repo"));
    }

    #[test]
    fn package_names_are_lowercase() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/Acme/Http\"\nkind = \"library\"\n",
        )
        .expect_err("mixed-case names should fail");
        assert!(err.contains("`github.com/acme/http`"), "{err}");

        let err = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\nkind = \"library\"\n\n[require]\n\"github.com/Acme/Dep\" = \"^1.0\"\n",
        )
        .expect_err("mixed-case dependencies should fail");
        assert!(err.contains("`github.com/acme/dep`"), "{err}");
    }

    #[test]
    fn manifests_record_their_version() {
        let manifest = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\nversion = \"1.2.0\"\nkind = \"library\"\n",
        )
        .expect("manifest");
        assert_eq!(manifest.version, Some(semver::Version::new(1, 2, 0)));
    }

    #[test]
    fn commit_selectors_are_full_shas() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\nkind = \"library\"\n\n[require]\n\"github.com/acme/dep\" = { commit = \"0123abc\" }\n",
        )
        .expect_err("short SHAs should fail");
        assert!(err.contains("full 40-character SHA"), "{err}");
    }

    #[test]
    fn rejects_conflicting_git_selectors() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/example/root\"\nkind = \"library\"\n\n[require]\n\"github.com/example/dep\" = { version = \"^1.0\", tag = \"v1.2.0\" }\n",
        )
        .expect_err("conflicting selectors should fail");

        assert!(err.contains("mutually exclusive"));
    }

    #[test]
    fn rejects_path_combined_with_git_fields() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/example/root\"\nkind = \"library\"\n\n[require]\n\"github.com/example/dep\" = { path = \"../dep\", git = \"https://github.com/example/dep.git\" }\n",
        )
        .expect_err("path plus git should fail");

        assert!(err.contains("`path` cannot be combined"));
    }

    #[test]
    fn rejects_duplicate_aliases() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/example/root\"\nkind = \"library\"\n\n[require]\n\"github.com/example/a\" = { version = \"^1.0\", alias = \"dep\" }\n\"github.com/example/b\" = { version = \"^1.0\", alias = \"dep\" }\n",
        )
        .expect_err("duplicate alias should fail");

        assert!(err.contains("multiple dependencies with name/alias 'dep'"));
    }

    #[test]
    fn manifests_record_their_taro_version() {
        let manifest = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\ntaro = \"0.1.0\"\n",
        )
        .expect("manifest");
        assert_eq!(manifest.taro, Some(semver::Version::new(0, 1, 0)));
        let err = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\ntaro = \"0.1.0-beta\"\n",
        )
        .expect_err("prerelease taro versions should fail");
        assert!(err.contains("release version"), "{err}");
    }

    #[test]
    fn aliases_are_identifiers_that_are_not_keywords() {
        let require = |dep: &str| {
            normalize_manifest(&format!(
                "[package]\nname = \"github.com/acme/root\"\n\n[require]\n{dep}\n"
            ))
        };
        // The default alias is the last name segment as written.
        let err = require("\"github.com/acme/is-even\" = \"^1.0\"").expect_err("hyphenated default");
        assert!(err.contains("`is-even` is not a valid alias"), "{err}");
        let err = require("\"github.com/acme/dep\" = { version = \"^1.0\", alias = \"private\" }")
            .expect_err("keyword alias");
        assert!(err.contains("`private` is not a valid alias"), "{err}");
        let err = require("\"github.com/acme/dep\" = { version = \"^1.0\", alias = \"_\" }")
            .expect_err("underscore alias");
        assert!(err.contains("not a valid alias"), "{err}");
        let err = require("\"github.com/acme/std\" = \"^1.0\"").expect_err("std alias");
        assert!(err.contains("reserved for the standard library"), "{err}");
        let manifest = require("\"github.com/acme/is-even\" = { version = \"^1.0\", alias = \"is_even\" }")
            .expect("valid alias");
        assert!(manifest.dependencies.contains_key("is_even"));
    }

    #[test]
    fn git_urls_never_carry_secrets() {
        let require = |git: &str| {
            normalize_manifest(&format!(
                "[package]\nname = \"github.com/acme/root\"\n\n[require]\n\"github.com/acme/dep\" = {{ version = \"^1.0\", git = \"{git}\" }}\n"
            ))
        };
        let err = require("https://alice:TOKEN@github.com/acme/dep.git").expect_err("password");
        assert!(err.contains("password or token"), "{err}");
        let err = require("https://github.com/acme/dep.git?token=TOKEN").expect_err("query");
        assert!(err.contains("query"), "{err}");
        require("https://alice@github.com/acme/dep.git").expect("a user name");
        require("git@github.com:acme/dep.git").expect("SSH");
        require("/work/team#2/dep?.git").expect("a local path");
        require("file:///work/team#2/dep.git").expect("a file URL");
    }

    #[test]
    fn the_standard_library_is_never_required() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\n\n[require]\n\"github.com/taro/std\" = { path = \"/std\", alias = \"stdlib\" }\n",
        )
        .expect_err("std comes with Taro");
        assert!(err.contains("the standard library comes with Taro"), "{err}");
    }

    #[test]
    fn import_aliases_are_always_usable() {
        let alias = |package: &str| super::import_alias(package).unwrap();
        assert_eq!(alias("github.com/acme/dep"), "dep");
        assert_eq!(alias("github.com/acme/is-even"), "is_even");
        assert_eq!(alias("https://github.com/acme/is-even.git"), "is_even");
        assert_eq!(alias("github.com/acme/func"), "_func");
        assert_eq!(alias("github.com/acme/2fa"), "_2fa");
        assert_eq!(alias("github.com/acme/std"), "_std");
    }

    #[test]
    fn declared_versions_are_read_without_the_rest_of_the_manifest() {
        use super::{Declared, read_declared};
        let newer = "[package]\nname = \"github.com/acme/new\"\ntaro = \"99.0.0\"\nkind = \"plugin\"\n";
        assert_eq!(
            read_declared(newer).unwrap(),
            Declared {
                name: Some("github.com/acme/new".into()),
                taro: Some(semver::Version::new(99, 0, 0)),
            }
        );
        assert_eq!(read_declared("[package]\nname = \"x\"\n").unwrap().taro, None);
        for invalid in ["taro = \"99.0.0-beta\"", "taro = \">=0.3\"", "taro = 1"] {
            let text = format!("[package]\nname = \"x\"\n{invalid}\n");
            assert!(read_declared(&text).is_err(), "{invalid}");
        }
    }

    #[test]
    fn a_package_is_required_once_whatever_its_spelling() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/acme/root\"\n\n[require]\n\"github.com/acme/dep\" = { version = \"^1.0\", alias = \"one\" }\n\"https://github.com/acme/dep.git\" = { version = \"^2.0\", alias = \"two\" }\n",
        )
        .expect_err("two spellings of one package should fail");
        assert!(err.contains("both require the package 'github.com/acme/dep'"), "{err}");
    }

    #[test]
    fn rejects_dependency_alias_matching_root_package() {
        let err = normalize_manifest(
            "[package]\nname = \"github.com/example/root\"\nkind = \"library\"\n\n[require]\n\"github.com/example/dep\" = { version = \"^1.0\", alias = \"root\" }\n",
        )
        .expect_err("root alias should fail");

        assert!(err.contains("cannot have alias/name matching"));
    }
}
