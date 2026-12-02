# Package Versions and Dependency Commands

Status: sections 1 (Taro versions) and 2 (multiple major versions), the alias rules and the
`generated_by` fix are implemented; the rest is proposed. Extends `docs/design/package-index.md` (phase 4).

This adds three things before 0.1.0: packages declare the Taro version they were written for, one
project can hold several major versions of a package, and `taro add`, `taro remove` and `taro update`
edit dependencies. The first two fix index and lock formats, so they land before the first release.

## 1. Taro Version

### Meaning

A package declares the Taro version it was written for:

```toml
[package]
name = "github.com/acme/http"
version = "1.2.0"
taro = "0.1.0"
```

- `taro` is a full version with no prerelease or build metadata.
- A missing `taro` always means `0.1.0`, whatever compiler reads it.
- Each Taro release carries a constant, `OLDEST_COMPATIBLE`: the oldest `taro` it still builds. It
  moves forward only when a release breaks existing packages.
- A package is buildable when `OLDEST_COMPATIBLE <= taro <= running`. A development compiler
  compares as its release version (`0.2.0-dev` counts as `0.2.0`).

Index lines record a fact (what the package was written for), and the compiler decides compatibility.
A Taro 0.2 that breaks nothing keeps 0.1 packages working. One that does raises `OLDEST_COMPATIBLE`, and
those packages stop being selected instead of failing inside a dependency nobody can edit. Lines never
need an upper bound, so the grammar can stay a single version.

`taro new` writes the running Taro's `major.minor.0`, or its `OLDEST_COMPATIBLE` when that is newer:
the earliest release in its minor version that the running Taro still builds.

### Checks

- **Building:** a package (root or dependency) that is not buildable is an error naming the package,
  its `taro`, and the supported range, before anything is compiled.
- **`taro publish`:** the release must declare `taro` and be buildable by the running Taro. It
  resolves the peeled tag's manifest against a fresh index snapshot, without the checkout's lock or
  overrides, and applies the bot's dependency check before opening the issue. A fresh consumer on the
  publishing Taro can therefore resolve the release; nothing is promised for other compilers.
- **The sync bot:** a new release must declare `taro`, and each dependency must have a non-yanked
  index version satisfying its requirement whose own `taro` is no newer than the release's. This is a
  sanity check on direct dependencies, not a guarantee about the graph. The bot never compares against
  its own version, so publishing never waits for the index repository to update its pinned bot.

### Index

- The line gains an optional `"taro":"0.1.0"` after `deps`. Lines without it, including every line
  published so far, keep their canonical encoding and mean `0.1.0`. The schema stays 1. Every
  first-release reader understands the field; the bot and index check are deployed before the first
  line that has it.
- The bot copies the field from the release's manifest. Clients require the fetched manifest's
  `taro` to mean the same version as the line's, absence counting as `0.1.0` on either side, so
  lines a bot from before the field wrote for `0.1.0` releases still resolve. See Rollout for when
  the bot is updated.
- A future change to the field's grammar is a schema bump: readers reject a whole package file
  when one line's value is invalid, but skip lines with a newer schema.

### Resolution

- A SemVer request first narrows by its range, yank status and any fixed commit, then skips versions
  that are not buildable. When versions were skipped only for `taro`, it prints a note naming the
  newest one and the Taro it needs. When nothing is left, the error says so.
- A direct-Git selection checks the selected manifest; an unbuildable one is an error.
- A locked selection that is no longer buildable is a lock miss, or an error under `--locked`. The
  check reads `taro` from each verified installed manifest, including yanked ones.

Later: a root-only override that tries to build a named package older than `OLDEST_COMPATIBLE`, for
an unmaintained dependency that a breaking release did not actually affect.

## 2. Multiple Major Versions

### Lines

- A version's compatible line is its major version when that is 1 or more, `0.minor` when the major
  is 0 and the minor is not, and `0.0.patch` otherwise. Prerelease and build metadata do not change
  the line: `2.0.0-rc.1` is on line 2.
- One project holds at most one copy of a package per line. Copies on different lines are different
  packages to the compiler: separate symbols, metadata and types.
- `[require]` is keyed by package name, so each manifest's alias names exactly one copy. A selected
  manifest that requires its own package name is an error naming that edge.
- A version's candidates are buildable, non-yanked index versions for indexed packages, and SemVer
  tags for unindexed packages (whose buildability is checked once fetched).

### Identity

- A SemVer selection uses a tag whose version equals the selected commit's manifest `version`. This is
  already required for indexed packages and now applies to unindexed packages too: a missing or
  different `version` is an error, not a skip. One commit therefore has one version and lies on one
  line, and copies on different lines always differ in revision.
- Compiler identifiers widen to 16 hex digits of hash, as lock nodes already are. A build rejects two
  distinct sources that produce the same identifier or node.
- Installed sources are shared by revision.

### Sources

- **Path dependencies** are root only, and their manifest name must equal the requested name.
  - One with a manifest `version` occupies that version's line and overrides every request placed
    there, which must accept its version. This is how a local fix to one line of a package is tested.
  - One without a `version` overrides every request for the name.
  - A fixed selector that would be overridden is a source conflict, so an exact pin keeps its meaning.
- **Fixed selectors** (`tag`, `branch`, `commit`, the default branch) still resolve directly against
  Git, as `package-index.md` section 7 says, so a branch with an unreleased fix stays usable. A SemVer
  request is satisfied only by a release, so when a fixed selection shares a line with one, its commit
  must be a release: an indexed release for an indexed package, or the peeled commit of a SemVer tag
  equal to its manifest `version` for an unindexed one. Otherwise it is a conflict; a root path
  override is the way to try an unreleased fix under other packages' SemVer requests. Two different
  fixed commits on one line are a conflict.
- **Fixed selections without a manifest `version`** share one unversioned line per package. They must
  resolve to the same commit, and a SemVer request for that package is a conflict.

### Resolution

Resolution is still greedy and without backtracking. It runs in passes over a snapshot of the previous
pass, so results never depend on the order packages are visited. Each pass:

1. Collects every request reachable from the root through the snapshot's selections. Requests from a
   copy that is no longer selected are dropped.
2. Occupies lines in this order:
   1. lines held by replayed lock edges;
   2. lines of path overrides and fixed selections, from their manifest `version`. A path override's
      version is the only candidate on its line;
   3. lines of SemVer requests that accept candidates on exactly one line;
   4. once any request reaches the package, lines held by the previous lock's entries for its name and
      URL that are still candidates (see Locks). These rank below lines with live requests.
3. Places SemVer requests that accept several lines (`>=1, <3`, `*`), in ascending order of the
   newest line they accept, then by request text. A line is eligible for a request when one of its
   candidates satisfies that request together with the line's requests and fixed selection so far.
   The request joins the newest eligible line with live requests, else the newest eligible line held
   only by a previous lock entry, else occupies its newest eligible line. A request with no candidate
   on any line is a provisional conflict.
4. Resolves each line's group to one version:
   - a group whose every request replayed keeps its locked revision, without consulting the index,
     yanked or not;
   - otherwise its path override or fixed selection;
   - otherwise its locked revision (the previous lock's entry for that name, URL and line, whether or
     not an edge reaches it) when that is still a candidate (not yanked, buildable) and satisfies the
     group;
   - otherwise the highest candidate on the line satisfying every request.
5. Records groups that fail as provisional conflicts, and leaves them unselected for the next pass.

Line assignments are kept per parent and alias, not per request text, so two parents with the same
request can sit on different lines. Passes repeat until the selections and every parent's edge
assignments stop changing. Provisional
conflicts that remain then are errors naming the requests involved. A pass that repeats an earlier
state is an error naming the packages involved.

This is Taro's own greedy policy, not a promise of Cargo's results. With releases `1.0`, `2.0` and
`3.0`, `>=1, <3` and `>=2, <4` share line 2. If the root requires `A ^1` and `B ^1`, `A 1.1` requires
`B =1.0.0` and `B 1.1` requires `A =1.0.0`, the passes alternate and end in the repeated-state error,
although a backtracking resolver would find a solution.

### Locks

Lockfile version 4:

- Edges map an alias to its node and its normalized request (`alias = { node, request }`), and the
  root's edges are recorded like every other package's. Editing any request is therefore visible as
  drift.
- Each entry keeps its URL, requests, revision, tree hash and `tag` (provenance), and its `version` is
  now the selected manifest's `version` rather than the tag's spelling. `tag` records the release tag
  whenever the commit passed the release check, including a branch or commit pin at a tagged release.
- A manifest request replays through its parent's edge for that alias. The edge holds when the target
  has the requested name, is still buildable, and:
  - for a Git target, has the request's transport URL, and:
    - for a SemVer request, its `version` satisfies the request and the entry itself shows it was
      selected as a release: `source_type = "index"`, or a `git` entry (the package was unindexed when
      locked) that records a SemVer request and a `tag` whose version equals its `version`. Any other
      entry, such as one reached only through a branch, commit or tag, does not satisfy a new SemVer
      request; that request is a lock miss.
    - for a fixed selector, the edge's recorded request equals the manifest's.
  - for a path target, the root still declares that path, the manifest there, read when building,
    has the name and either no version or a version the request accepts, and the request is not a
    fixed selector the override would conflict with.
  After replay, each package name holds at most one revision per line; groups that break this are lock
  misses. A locked build never needs the index or a ref lookup, and the lock is never ambiguous.
- Requests that do not replay are lock misses, resolved fresh (or an error under `--locked`), with
  locked revisions preferred as above.
- `generated_by` is provenance, not content: lock comparisons ignore it, so a compatible Taro upgrade
  never causes `--locked` drift.
- Version 3 locks are regenerated, except under `--locked` or in CI, which ask for `--update-lock`.

### Messages

- "Compiling", resolver errors and lock-drift messages name the version once a package has two copies.
- A type mismatch between two types of the same name from different copies of one package adds a note
  naming both versions.

The language server already refuses every dependency except `std`; it gets multiple copies when it
starts resolving dependencies, using the same identifiers as the command line.

## 3. Dependency Commands

Each command holds an exclusive lock on the project from reading the manifest until both files are
replaced. Builds that rewrite `package.lock` take the same lock and re-read both files once they
hold it. A build that would report lock drift first re-reads both files under the project lock, so a command
finishing between the build's two reads is not mistaken for drift. Whenever both are needed, the project lock
is taken before the package cache lock: a build
that finds the lockfile needs rewriting releases the cache lock, takes the project lock, re-reads
both files and resolves again if they changed. The command resolves the proposed manifest
first and changes nothing when that fails. On success it writes both files to temporary siblings and
renames the lockfile and then the manifest. A failure between the renames leaves the old manifest
with a newer lock, which the next build treats as drift; the command reports it.

- `taro add <name>[@<requirement>]` adds a dependency.
  - With no requirement it uses `^<newest>`: the newest candidate. `@1.2` means `^1.2`.
    Requirements with shell syntax need quoting: `taro add 'github.com/acme/http@>=1.2'`.
  - `--alias` sets the alias. Without it, the default alias is used when valid; otherwise `taro add`
    derives one from the name, replacing `-` and `.` with `_`, and asks for `--alias` when that is
    invalid or already used.
  - `--path <dir>` reads the package name from that directory's manifest. `--git <url>`, `--tag`,
    `--branch` and `--commit` add the other source kinds.
  - Adding a name that is already required is an error, unless `--force` replaces it.
- `taro remove <name or alias>` removes a dependency, and the lock entries nothing needs anymore.
- `taro update` re-resolves everything, as `--update-lock` does.
  `taro update <name>...` drops those packages' entries and every edge into them, so they neither hold
  lines nor win the locked-revision preference, and their lines are placed again (duplicates can
  collapse). Every other edge that still replays stays; new requirements are added; selections nothing
  reaches are removed. A full update drops every entry.
- All three print what changed (`http 1.6.0 -> 1.9.2`, `+ io 0.3.1`, `- old 1.0.0`). They refuse only
  under an explicit `--locked`; `CI` alone does not stop them, as it does not stop `--update-lock`.

### Aliases

- The default alias is the last name segment as written. Index lines record the alias as manifests
  resolve it, so this never changes.
- An alias, given or default, must be a Taro identifier, not a keyword, and not `std`, which the
  build reserves for the standard library. A manifest that breaks this is rejected when read, naming
  the dependency, instead of failing where the alias is used.
- Two requirements naming the same package after name normalization are an error, whatever their
  aliases.
- The sync bot refuses releases whose manifest breaks these rules.

## 4. Order

1. The `taro` field and lock fixes: manifest, `OLDEST_COMPATIBLE`, index line, bot and index check,
   publish, resolver, `taro new`, alias validation, `generated_by`.
2. Multiple major versions: the resolver passes, line assignments per parent and alias (replacing
   the resolution map keyed by request), lockfile v4, wider identifiers, version-tag agreement for
   unindexed packages, path overrides, messages.
3. The dependency commands.

Each is a separate pull request with focused tests; the first two land before 0.1.0.

### Rollout

Both index workflows (`sync.yml` and `check.yml`) move to the first pull request's merge commit
together and as soon as it lands. Until then the bot records no `taro`, and its checker rejects
lines that have one. Index lines never change once written, so a release declaring a version other
than `0.1.0` that the old bot indexes stays wrong for good. Lines it writes for `0.1.0` releases stay
valid.
