//! Which packages this Taro can build, from the Taro version each package
//! declares it was written for. See `docs/design/package-versions.md`
//! section 1.

use semver::Version;

/// The oldest `taro` version this compiler still builds. It moves forward
/// only when a release breaks existing packages.
pub const OLDEST_COMPATIBLE: Version = Version::new(0, 1, 0);

/// What a package without a `taro` field was written for, whatever compiler
/// reads it, so its meaning never changes.
pub const UNDECLARED: Version = Version::new(0, 1, 0);

/// This compiler's release version. A development build compares as the
/// release it leads to (`0.2.0-dev` counts as `0.2.0`).
pub fn running() -> Version {
    release(env!("CARGO_PKG_VERSION"))
}

fn release(version: &str) -> Version {
    let version = Version::parse(version).expect("the compiler's version is SemVer");
    Version::new(version.major, version.minor, version.patch)
}

/// The `taro` field a manifest declares, or what its absence means.
pub fn declared(taro: Option<&Version>) -> &Version {
    static UNDECLARED_VERSION: Version = UNDECLARED;
    taro.unwrap_or(&UNDECLARED_VERSION)
}

/// Whether a package written for `taro` builds on this compiler.
pub fn buildable(taro: Option<&Version>) -> bool {
    buildable_on(declared(taro), &OLDEST_COMPATIBLE, &running())
}

fn buildable_on(taro: &Version, oldest: &Version, running: &Version) -> bool {
    oldest <= taro && taro <= running
}

/// Fails with a message naming `package` when it does not build here.
pub fn check(package: &str, taro: Option<&Version>) -> Result<(), String> {
    if buildable(taro) {
        return Ok(());
    }
    let running = running();
    let taro = declared(taro);
    Err(if *taro > running {
        format!("'{package}' is written for Taro {taro}, newer than this Taro ({running}); upgrade Taro")
    } else {
        format!(
            "'{package}' is written for Taro {taro}, which this Taro ({running}) no longer builds; \
             it builds packages written for Taro {OLDEST_COMPATIBLE} to {running}"
        )
    })
}

/// The checks every `taro` value must pass: a plain release version, and no
/// older than the first Taro.
pub fn validate(taro: &Version) -> Result<(), String> {
    if !taro.pre.is_empty() || !taro.build.is_empty() {
        return Err(format!(
            "`taro` must be a release version such as `0.1.0`, not `{taro}`"
        ));
    }
    if *taro < UNDECLARED {
        return Err(format!("`taro` cannot be older than {UNDECLARED}, the first Taro"));
    }
    Ok(())
}

/// What `taro new` writes: this minor version's first release, or the oldest
/// version this Taro still builds when that is newer.
pub fn for_new_package() -> Version {
    for_new_package_on(&OLDEST_COMPATIBLE, &running())
}

fn for_new_package_on(oldest: &Version, running: &Version) -> Version {
    Version::new(running.major, running.minor, 0).max(oldest.clone())
}

#[cfg(test)]
mod tests {
    use super::{buildable_on, for_new_package_on, release, validate};
    use semver::Version;

    fn v(text: &str) -> Version {
        Version::parse(text).unwrap()
    }

    #[test]
    fn packages_build_between_the_oldest_compatible_and_running_versions() {
        let (oldest, running) = (v("0.2.0"), v("0.3.1"));
        assert!(!buildable_on(&v("0.1.9"), &oldest, &running));
        assert!(buildable_on(&v("0.2.0"), &oldest, &running));
        assert!(buildable_on(&v("0.3.1"), &oldest, &running));
        assert!(!buildable_on(&v("0.3.2"), &oldest, &running));
    }

    #[test]
    fn development_builds_compare_as_their_release() {
        assert_eq!(release("0.2.0-dev"), v("0.2.0"));
        assert_eq!(release("0.2.0+abc"), v("0.2.0"));
    }

    #[test]
    fn new_packages_target_the_minor_release_unless_it_is_too_old() {
        assert_eq!(for_new_package_on(&v("0.1.0"), &v("0.1.3")), v("0.1.0"));
        assert_eq!(for_new_package_on(&v("0.2.3"), &v("0.2.5")), v("0.2.3"));
    }

    #[test]
    fn taro_versions_are_plain_releases() {
        assert!(validate(&v("0.1.0")).is_ok());
        assert!(validate(&v("0.1.0-beta")).is_err());
        assert!(validate(&v("0.1.0+build")).is_err());
        assert!(validate(&v("0.0.9")).is_err());
    }
}
