use crate::constants::{CACHE_HOME, LANGUAGE_HOME};
use ecow::EcoString;
use std::path::{Path, PathBuf};

/// Normalize a package identifier into the canonical `host/owner/repo` form.
///
/// Taro package identifiers intentionally do not support extra path segments
/// yet. Monorepo-style package IDs need a separate source-root policy before
/// they can be accepted safely.
pub fn normalize_module_path(input: &str) -> Result<String, String> {
    let mut s = input.trim().replace('\\', "/");

    if let Some(rest) = s.strip_prefix("https://") {
        s = rest.to_string();
    } else if let Some(rest) = s.strip_prefix("http://") {
        s = rest.to_string();
    } else if let Some(rest) = s.strip_prefix("ssh://") {
        s = rest.to_string();
    } else if let Some(rest) = s.strip_prefix("git@")
        && let Some((host, path)) = rest.split_once(':')
    {
        s = format!("{host}/{}", path);
    }

    while s.contains("//") {
        s = s.replace("//", "/");
    }
    s = s.trim_end_matches('/').to_string();
    if s.is_empty() {
        return Err("empty module path".into());
    }

    let (host, rest) = s
        .split_once('/')
        .ok_or_else(|| "module path must be host/owner/repo".to_string())?;

    let mut parts: Vec<&str> = rest.split('/').collect();
    if parts.len() != 2 {
        return Err("module path must be host/owner/repo".into());
    }

    parts[1] = parts[1].trim_end_matches(".git");

    if host.is_empty()
        || host == "."
        || host == ".."
        || !host
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '.' || c == '-')
    {
        return Err("invalid host segment".into());
    }

    for seg in &parts {
        // Names become paths, so `.` and `..` would leave their directory.
        if seg.is_empty()
            || *seg == "."
            || *seg == ".."
            || !seg
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '.' || c == '-' || c == '_')
        {
            return Err(format!("invalid path segment `{seg}`"));
        }
    }

    let path = format!("{host}/{}", parts.join("/"));
    if path.chars().any(|c| c.is_ascii_uppercase()) {
        // Names are locations, and hosts like GitHub ignore case, so a name
        // written two ways would be two packages for the same repository.
        return Err(format!(
            "package names are lowercase; write `{}`",
            path.to_ascii_lowercase()
        ));
    }
    Ok(path)
}

pub fn derive_git_url(module_path: &str) -> Option<EcoString> {
    if module_path.starts_with("http://")
        || module_path.starts_with("https://")
        || module_path.starts_with("ssh://")
        || module_path.starts_with("git@")
    {
        return Some(module_path.into());
    }

    let mut parts = module_path.split('/');
    let host = parts.next()?;
    let owner = parts.next()?;
    let repo = parts.next()?;
    Some(
        format!(
            "https://{}/{}/{}.git",
            host,
            owner,
            repo.trim_end_matches(".git")
        )
        .into(),
    )
}

pub fn infer_language_home_from_executable(exe_path: &Path) -> Option<PathBuf> {
    let bin_dir = exe_path.parent()?;
    if bin_dir.file_name()?.to_str()? != "bin" {
        return None;
    }

    let toolchain_root = bin_dir.parent()?;
    let taro_lib = toolchain_root.join("lib").join("taro");
    taro_lib.is_dir().then(|| toolchain_root.to_path_buf())
}

pub fn language_home() -> Result<PathBuf, String> {
    if let Some(val) = std::env::var_os(LANGUAGE_HOME) {
        let path = PathBuf::from(val);
        return path.canonicalize().map_err(|e| {
            format!(
                "{}='{}' is not a valid directory: {}",
                LANGUAGE_HOME,
                path.display(),
                e
            )
        });
    }

    // Resolve symlinks first: an installer may link `taro` from a directory
    // on PATH into the toolchain's own `bin/`.
    if let Ok(exe_path) = std::env::current_exe().and_then(|path| path.canonicalize())
        && let Some(path) = infer_language_home_from_executable(&exe_path)
    {
        return path.canonicalize().map_err(|e| {
            format!(
                "inferred {}='{}' from executable '{}' but it is not a valid directory: {}",
                LANGUAGE_HOME,
                path.display(),
                exe_path.display(),
                e
            )
        });
    }

    Err(format!(
        "failed to resolve {}.\nSet {} to your taro toolchain root, or install taro under <toolchain>/bin with compiler libraries under <toolchain>/lib/taro.",
        LANGUAGE_HOME, LANGUAGE_HOME
    ))
}

/// Directory for downloaded package repositories and installed sources.
///
/// `TARO_CACHE` overrides it. Otherwise this follows the language server's
/// cache: `$XDG_CACHE_HOME/taro`, then `~/Library/Caches/taro` on macOS or
/// `~/.cache/taro` elsewhere.
pub fn cache_home() -> Result<PathBuf, String> {
    cache_home_from(
        std::env::consts::OS,
        &|name| std::env::var_os(name).filter(|value| !value.is_empty()),
    )
}

fn cache_home_from(
    os: &str,
    variable: &dyn Fn(&str) -> Option<std::ffi::OsString>,
) -> Result<PathBuf, String> {
    if let Some(path) = variable(CACHE_HOME) {
        let path = PathBuf::from(path);
        return if path.is_absolute() {
            Ok(path)
        } else {
            Err(format!("{CACHE_HOME}='{}' must be an absolute path", path.display()))
        };
    }
    if let Some(path) = variable("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .filter(|path| path.is_absolute())
    {
        return Ok(path.join("taro"));
    }
    let relative = if os == "macos" {
        "Library/Caches/taro"
    } else {
        ".cache/taro"
    };
    variable("HOME")
        .map(PathBuf::from)
        .filter(|path| path.is_absolute())
        .map(|home| home.join(relative))
        .ok_or_else(|| {
            format!("cannot locate a cache directory; set {CACHE_HOME} to an absolute path")
        })
}

pub fn get_package_name(input: &str) -> Result<EcoString, String> {
    let s = input.trim();

    if s.is_empty() || s.ends_with('/') {
        return Err("invalid package name".to_string());
    }

    let mut parts = s.split('/');
    let (host, author, package) = (parts.next(), parts.next(), parts.next());

    if let (Some(h), Some(a), Some(p)) = (host, author, package) {
        if !h.is_empty() && !a.is_empty() && !p.is_empty() && parts.next().is_none() {
            return Ok(p.into());
        }
    }

    Err("invalid package name".to_string())
}

#[cfg(test)]
mod tests {
    use super::{
        cache_home_from, derive_git_url, infer_language_home_from_executable,
        normalize_module_path,
    };

    #[test]
    fn module_paths_cannot_contain_dot_segments() {
        assert_eq!(
            normalize_module_path("github.com/acme/http.rs").unwrap(),
            "github.com/acme/http.rs"
        );
        for bad in [
            "github.com/../x",
            "github.com/acme/..",
            "github.com/./x",
            "github.com/acme/.",
            "../acme/x",
            "./acme/x",
            "github.com/acme/...git",
        ] {
            assert!(normalize_module_path(bad).is_err(), "{bad}");
        }
    }
    use std::{ffi::OsString, path::PathBuf};

    fn variables(pairs: &[(&str, &str)]) -> impl Fn(&str) -> Option<OsString> {
        let pairs: Vec<(String, String)> = pairs
            .iter()
            .map(|(name, value)| (name.to_string(), value.to_string()))
            .collect();
        move |name| {
            pairs
                .iter()
                .find(|(key, _)| key == name)
                .map(|(_, value)| OsString::from(value))
        }
    }

    #[test]
    fn package_cache_lives_outside_the_toolchain() {
        let home = [("HOME", "/Users/someone")];
        assert_eq!(
            cache_home_from("macos", &variables(&home)),
            Ok(PathBuf::from("/Users/someone/Library/Caches/taro"))
        );
        assert_eq!(
            cache_home_from("linux", &variables(&home)),
            Ok(PathBuf::from("/Users/someone/.cache/taro"))
        );
        let xdg = [("HOME", "/home/someone"), ("XDG_CACHE_HOME", "/var/cache/someone")];
        assert_eq!(
            cache_home_from("linux", &variables(&xdg)),
            Ok(PathBuf::from("/var/cache/someone/taro"))
        );
        let relative_xdg = [("HOME", "/home/someone"), ("XDG_CACHE_HOME", "cache")];
        assert_eq!(
            cache_home_from("linux", &variables(&relative_xdg)),
            Ok(PathBuf::from("/home/someone/.cache/taro"))
        );
        let explicit = [("HOME", "/home/someone"), ("TARO_CACHE", "/srv/taro-cache")];
        assert_eq!(
            cache_home_from("linux", &variables(&explicit)),
            Ok(PathBuf::from("/srv/taro-cache"))
        );
        assert!(cache_home_from("linux", &variables(&[("TARO_CACHE", "relative")])).is_err());
        assert!(cache_home_from("linux", &variables(&[])).is_err());
    }
    use crate::test_support::TempDir;
    use std::fs::create_dir_all;

    #[test]
    fn names_imply_an_https_url() {
        assert_eq!(
            derive_git_url("github.com/acme/http").as_deref(),
            Some("https://github.com/acme/http.git")
        );
    }

    #[test]
    fn infers_language_home_from_toolchain_bin_layout() {
        let root = TempDir::new("toolchain-home");
        create_dir_all(root.join("lib").join("taro")).expect("toolchain lib");

        let inferred =
            infer_language_home_from_executable(&root.join("bin").join("taro")).expect("home");

        assert_eq!(inferred, root.as_ref());
    }

    #[test]
    fn does_not_infer_language_home_without_toolchain_layout() {
        let root = TempDir::new("toolchain-home-missing-lib");

        assert_eq!(
            infer_language_home_from_executable(&root.join("bin").join("taro")),
            None
        );
        assert_eq!(
            infer_language_home_from_executable(&root.join("target").join("debug").join("taro")),
            None
        );
    }
}
