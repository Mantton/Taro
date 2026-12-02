# Packages

Taro packages use a `package.toml` manifest, a conventional `src/` directory,
and a generated `package.lock`.

## Create a Package

`taro new` accepts a full three-segment package identifier:

```bash
taro new github.com/acme/app
taro new github.com/acme/lib --kind library
taro new github.com/acme/tool --kind both
```

`build`, `check`, `run`, `test` and `bench` take a source file or package
directory and default to the current directory, so `cd app && taro run` runs
the package.

Package kinds are:

- `executable`: `src/main.tr`
- `library`: `src/lib.tr`
- `both`: `src/lib.tr` and `src/main/main.tr`

## Manifest

`[package].name` must use exactly `<host>/<author>/<project>`, in lowercase: a
package's name is where it lives, and hosts such as GitHub ignore case, so
`github.com/Acme/App` would otherwise be a second name for the same package.
`version` is the release the source is, matching its tag. `taro` is the Taro
version the package is written for (see below). `kind` defaults to
`executable`. `no_std_prelude = true` disables the automatic `std::prelude`
scope for bootstrap packages such as std.

```toml
[package]
name = "github.com/acme/app"
version = "0.1.0"
taro = "0.1.0"
kind = "executable"

[require]
"github.com/acme/parser" = { version = "^1.2", alias = "parser" }
"github.com/acme/local-lib" = { path = "../local-lib", alias = "local" }
```

Dependencies support semantic-version requests, tags, branches, commits,
aliases, and root-local paths:

```toml
[require]
"github.com/acme/a" = "^1.0"
"github.com/acme/b" = { tag = "v2.1.0" }
"example.com/acme/c" = { git = "git@example.com:acme/c.git", branch = "main" }
"github.com/acme/d" = { commit = "0123456789abcdef0123456789abcdef01234567" }
```

`version`, `tag`, `branch`, and `commit` are mutually exclusive selectors.
`commit` takes a full 40-character SHA. `path` cannot be combined with Git
fields. An otherwise empty detailed Git dependency uses the remote's default
branch. Semantic-version requests for packages in the package index select
among their published, non-yanked versions (see below). For other packages
they select Git tags such as `1.2.3` or `v1.2.3`; both spellings of one version
must point at the same commit. `tag`, `branch` and `commit` always resolve
against Git.

Code refers to a dependency by its alias: `alias`, or else the last segment of
its name. An alias must be an identifier that is not a keyword, and `std` is
reserved for the standard library, so a name such as `github.com/acme/is-even`
needs an explicit alias (`alias = "is_even"`). A package can be required only
once per manifest, however its name is spelled. The standard library comes
with Taro and is never required. Doctests import the library they document
under a derived alias: `-` and `.` become `_`, with a leading `_` when the
result is a keyword or starts with a digit (`is_even`, `_func`).

A package is fetched from the HTTPS URL its name implies. `git` sets a
different URL, such as SSH, a mirror or a local path. It only says where to
fetch from, never which commit to use, and only the root manifest may set it.

### Taro Versions

`taro` is a plain release version such as `0.1.0`; a package without it is
treated as written for Taro 0.1.0. Each Taro builds packages written for its
own version or older, back to the oldest version it still supports, which
moves forward only when a release breaks existing packages. `taro new` writes
the current minor release (`0.1.0` on any 0.1.x).

Building a package (the root or a dependency) that this Taro cannot build is
an error naming both versions. Resolution skips published releases this Taro
cannot build, with a note naming the newest one skipped; a locked one is
resolved again, or is an error under `--locked`.

## Resolution and Locking

A project holds at most one copy of a package per compatible line: the major
version when it is 1 or more, `0.minor` for `0.x` versions, and `0.0.patch`
for `0.0.x` versions. Requests on one line share a copy, at the highest
release that satisfies all of them. Requests on different lines, such as
`^1` from one package and `^2` from another, get a copy each. Copies are
separate packages to the compiler, so a type from one copy is not the type of
the same name from another; build output and type errors name the version
when a project has several copies of a package. A request that accepts
several lines (`>=1, <3`) joins the newest one already in use.

For packages outside the index, a release is a SemVer tag whose commit
declares that same `version`; a tag that disagrees with its manifest is an
error. A `tag`, `branch` or `commit` dependency on a line that also has
SemVer requests must select a release, and two different fixed commits on one
line conflict. Dependencies without a `version` share a single line, which
cannot be combined with SemVer requests for the package.

A root path dependency replaces the copy on its manifest version's line, so
`{ path = "../dep" }` with version `1.9.0` serves every `^1` request in the
project, each of which must accept `1.9.0`. One without a `version` replaces
every copy. Path dependencies are allowed only in the root manifest.

Resolution does not backtrack. When selections keep changing between passes,
for example two packages whose newer releases each pin an older release of the
other, it is an error naming the packages; tighten a request to settle it.

`package.lock` records each package's revision and version, the tag it was
selected through, a hash of its source tree, its dependencies with the
requests that selected them, and the requests it satisfies. Editing a request
in any manifest is visible as drift. Path dependencies are recorded relative to the lockfile, so a
committed lock works in any checkout. Lockfiles from older versions of taro are
regenerated automatically, except under `--locked` or in CI, which ask for
`--update-lock`.

- `--locked` requires an existing up-to-date lockfile and never rewrites it.
- `--update-lock` resolves current requests and refreshes the lockfile.
- A truthy `CI` enables the same drift checks as `--locked`; unset, empty, `0`,
  `false`, and `no` disable this behavior (case-insensitively). `--update-lock`
  explicitly permits refreshing the lockfile even in CI.

### Dependency Commands

`taro add`, `taro remove` and `taro update` edit `package.toml` and
`package.lock` in the current directory together. Each resolves the result
first and changes nothing when that fails, then prints what changed:

```text
$ taro update
github.com/acme/http 1.6.0 -> 1.9.2
+ github.com/acme/io 0.3.1
- github.com/acme/old 1.0.0
```

- `taro add <name>[@<requirement>]` adds a dependency. Without a requirement
  it requires the newest release as `^<version>`; `@1.2` means `^1.2`. Quote
  requirements the shell would read: `taro add 'github.com/acme/http@>=1.2'`.
  - `--alias` sets the alias. Without it, the last segment of the name is used
    when it is a valid alias; otherwise `-` and `.` become `_`, and an alias
    that is still invalid, or already used, needs `--alias`.
  - `--path <dir>` adds the package in that directory, named by its manifest.
    `--git <url>` fetches from another URL, and `--tag`, `--branch` and
    `--commit` select a revision instead of a release.
  - A package that is already required is an error, unless `--force`
    replaces its requirement.
- `taro remove <name or alias>` removes a dependency, and the lock entries
  nothing needs anymore.
- `taro update` resolves every dependency again, as `--update-lock` does.
  `taro update <name or alias>...` resolves only those packages again; every
  other locked selection that still satisfies its requests stays.

They refuse only an explicit `--locked`; `CI` does not stop them. A command
holds a lock on the project while it works, and builds never read the two
files halfway through one.

The language server reads the same lockfile and installed sources, offline.
After editing `package.toml` by hand, run `taro build` (or `taro update`) so
the editor sees the new dependencies; a dependency command already leaves
them ready.

### The Package Index

The package index lists published releases of public `github.com` packages:
for each version, the tag and commit it was published from, a hash of its
source tree, and its dependencies. It is a Git repository,
[`github.com/Mantton/taro-index`](https://github.com/Mantton/taro-index), and
`taro` keeps a copy in the package cache. Set `TARO_INDEX` to use another
index URL.

- A fresh resolution (no lock entry, or `--update-lock`) refreshes the copy
  first. Only fast-forwards are accepted, so a rewritten index history is
  refused; an index that is behind the local copy leaves the copy as it is. If
  the index cannot be refreshed or read, `github.com` packages fail to resolve
  instead of falling back to Git. Packages on other hosts never need the
  index.
- A semantic-version request for an indexed package selects the highest
  matching version that is not yanked. Its release tag must still point at the
  published commit, and the fetched tree hash, manifest version and manifest
  dependencies must match the index. A `tag`, `branch` or `commit` request for
  the same package fixes the commit first, and the version is chosen among the
  releases published from it.
- A `github.com` package the index does not list resolves through Git, as
  above.
- The `taro` version in a release's manifest must match the index too (a
  missing one is 0.1.0 on either side), and
  releases this Taro cannot build are skipped.
- Locked builds never refresh the index or need it; under `--locked` a
  missing lock entry is an error before anything is fetched. Lock entries
  record `source_type = "index"` for releases resolved through it. A build
  warns when its local copy says a locked version was yanked, and still builds
  it; `--update-lock` moves to a published version.

### Publishing

Public `github.com` packages are published from their own repository. The
package must be at the repository root, and its name must be the repository's
`github.com/<owner>/<repo>`, in lowercase.

1. Set `version` in `package.toml`, commit, and tag that commit with the
   version: `git tag v1.2.0` (or `1.2.0`).
2. Push the tag: `git push origin v1.2.0`.
3. Run `taro publish` in the package root. It checks the release the way the
   index will and resolves the tagged release from scratch, as a new user of
   it would, then opens a sync issue on the index repository with the GitHub
   CLI (`gh`), or prints a link that opens one. The release must declare
   `taro`, and this Taro must be able to build it.

The index's sync bot reads the repository's tags, validates each new release
and appends it, then closes the issue with the result. It checks that:

- the manifest's `name` and `version` match the package and its tag, and it
  declares `taro`;
- every dependency is a plain version requirement, with a valid alias, on an
  indexed package with a published version that satisfies it and is written
  for the release's Taro version or older;
- the tree has no symlinks, submodules, `.git` paths or case collisions.

Pushing a tag is the only authority needed. The index records the
repository's GitHub ID on first publish; if the repository is later renamed or
replaced, the package is frozen until a maintainer repairs it. Published
versions never change, even if their tag is moved.

To yank a version, push a tag named `yank/` plus its release tag, such as
`yank/v1.2.0`, and run `taro publish --sync`. Clients stop selecting it but
keep building lockfiles that use it. Deleting the tag and syncing again
unyanks it. The index maintainers can also block a version or a whole package
(for example after a takedown request); a blocked version stays yanked
whatever the tags say.

A sync examines new tags newest first, so old version tags from before a
repository used Taro never hold up new releases. It adds at most 32 versions
at a time; run `taro publish --sync` again for the rest.

### The Cache

Downloaded repositories and installed package sources live in a per-user
cache, outside the SDK, so a read-only or system-wide installation works and
upgrades keep it: `$TARO_CACHE` if set, otherwise `$XDG_CACHE_HOME/taro`, then
`~/Library/Caches/taro` on macOS or `~/.cache/taro` elsewhere.

Private repositories authenticate the way `git` does: HTTPS remotes use your
Git credential helpers (for example `gh auth setup-git` or the macOS keychain),
and SSH remotes use your SSH agent. Helpers come from your system and global
Git config, never from a project's own repository, and must answer within 30
seconds; Taro never prompts, and needs `git` installed to use them. To pick
an account, name it in the URL: `git = "https://alice@github.com/acme/private.git"`.
A `git` URL cannot carry a password, token, query or fragment. The user name
is not secret: it is recorded in `package.lock`, so never put a token there.

A dependency's tree may not contain symlinks, submodules, `.git` paths, or two
paths that differ only in case or Unicode normalization. Installed sources are
written byte for byte from Git, so no checkout filters or line-ending
conversion apply.

A locked build whose installed sources match their locked hash uses them
without fetching anything. Otherwise the locked commit is fetched by its SHA,
or through its recorded tag if the tag still points at it, and verified
against the lock before it is installed; a moved tag never changes what a lock
installs. Only the selected commit is fetched, shallowly where the server
allows it.
Concurrent builds share the cache safely: dependency resolution holds a lock on
it, and an installed revision is never rewritten while other builds read it.

Path dependencies are allowed only in the root manifest; transitive path
dependencies are rejected.
