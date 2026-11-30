# Package Index

This document specifies how Taro packages are named, published, yanked, resolved and installed once
the package index exists. It replaces the clone-every-dependency model described in
[`docs/packages.md`](../packages.md) for public packages, and keeps direct Git for everything else.

Status: approved design. Phases 1–3 (section 12) are implemented. The sync bot is `taro-index-sync`
(crate `taro-package`, which builds without LLVM), run by the index repository's workflows. Phase 2 reads an
indexed release's dependency edges from its fetched manifest, verified against the index line, rather
than from the index alone (section 7); this selects the same releases without backtracking. It does fetch
candidates that a later constraint displaces, so if the root asks for `A ^1` and a transitive
dependency later pins `A` to `1.2.0`, a missing `1.3.0` tag fails resolution even though the final graph
is available. Taking edges from the index so displaced candidates are never fetched is a follow-up, and
that case is its regression test.

## 1. Goals and Constraints

- Reproducible builds, immutable versions, yanking, fast resolution, private packages.
- **No hosted registry service.** No accounts, tokens, upload API or blob storage run by the project.
  Static hosting on GitHub (a repository and Actions) is the only infrastructure.
- Package source stays in its authors' repositories. The index only records metadata that points at it.

Accepted cost: the index does not store source. If an author deletes a repository, its versions cannot
be rebuilt on a machine that never fetched them. Machines with the source in their cache, including
locked builds, keep working.

## 2. Identity

- A package's name is its location: `host/owner/repo`, lowercase only. The Git URL is derived from the
  name and never stored in the index.
- Renaming a repository creates a new package. Mirrors are configured on the client with Git's
  `url.<base>.insteadOf`.
- In v1 only public `github.com` repositories are indexed. Packages on other hosts resolve through
  direct Git (section 7).
- Monorepos are not supported in v1. The name form `host/owner/repo/sub/dir` with tags
  `sub/dir/v1.2.3` is reserved for them. `yank` may not be the first subdirectory segment.

## 3. Index Repository

The index lives in [`Mantton/taro-index`](https://github.com/Mantton/taro-index) (`TARO_INDEX` overrides the URL):

- Its default branch is protected: no force pushes or deletion. Only the sync bot and the maintainer
  can write. A CI check rejects any human pull request that changes or removes an existing line.
- One file per package at its name, for example `github.com/acme/http.json`, holding one JSON line per
  version:

```json
{"schema":1,"version":"1.2.0","tag":"v1.2.0","commit":"<40 hex>","tree_hash":"<scheme>:<hex>","deps":[{"name":"github.com/acme/io","req":"^0.3","alias":"io"}],"repo_id":123,"yanked":false}
```

- `repo_id` is the GitHub numeric repository ID, pinned when the package is first published.
- `deps` keeps each dependency's package name, version requirement and alias.
- Lines are append-only. The only field that ever changes is `yanked`.

## 4. Canonical Tree Hash

The tree hash replaces today's `blake3:` directory hash, which can collide and ignores file modes.

- It is computed from Git objects at the commit, never from a checked-out working tree.
- Entries are sorted bytewise by full path. Each entry contributes its mode, its length-prefixed path
  and its length-prefixed blob content.
- The scheme name is part of the value, so it can change later without ambiguity.

Tree rules, applied to indexed and direct-Git packages alike:

- Reject submodules, every symlink (mode `120000`), unsafe paths (absolute, `..`, `.git`), and paths
  that collide under case folding or Unicode normalization.
- Reject trees nested more than 64 directories deep, or naming more than a million files and
  directories (or 256 MiB of paths). Shared subtrees let a small download name far more paths than it
  stores, so these limits apply while the tree is read.

Installation writes each blob's raw bytes with the mode from its tree entry. No checkout filters,
line-ending conversion or `ident` expansion apply. The installed directory therefore hashes to the
same value, and every lock hit re-verifies it before use. Verification rejects symlinks without
following them.

A hidden command, `taro package describe --json`, computes the hash and the index line for a commit.
The client and the sync bot share it.

## 5. Publishing

1. The author pushes a SemVer tag (`1.2.0` or `v1.2.0`) whose manifest `version` matches it.
2. `taro publish` checks the package locally, then opens a prefilled sync issue on the index repository,
   through `gh` when available.
3. The issue triggers the sync workflow.

The sync workflow:

- Takes its inputs through environment variables validated by strict patterns, pins its actions by
  commit SHA, never builds or runs package code, and caps download size and run time.
- Each run drains every open sync issue. A newly queued run may cancel a pending one, so correctness
  relies on draining, not on run ordering.

For each package it:

1. Confirms the repository's numeric ID matches the pinned `repo_id`, and that its current
   `owner/repo` matches the package name, compared case-insensitively. On a mismatch the package is
   frozen: no appends, yanks or unyanks. Only a manual maintainer commit recovers it.
2. Lists the remote's tags. For each SemVer tag not yet indexed, it shallow-fetches the commit and runs
   `describe`.
3. Appends a line only when all of these hold:
   - the name is lowercase, and the manifest `name` equals the package path;
   - the manifest `version` equals the tag's version;
   - every dependency is a plain SemVer requirement on a package already in the index, with at least one
     version that satisfies it;
   - the tree passes section 4's rules;
   - the version is not already indexed, comparing versions without build metadata;
   - `1.2.0` and `v1.2.0` do not point at different commits.
4. Leaves an indexed version unchanged when its tag has moved, and reports that on the issue.

New tags are examined newest first, so old version tags from before a repository used Taro never hold
up new releases. One sync adds at most 32 versions and examines at most 128 tags in 240 seconds; it
writes what it validated and the next sync continues. Each release is limited to 64 MiB downloaded,
20,000 files and 256 MiB of file content before it is hashed.

Every line the bot writes is the compact JSON encoding of its entry, fields in order, and the index
check requires that of every line. A yank therefore changes exactly the `yanked` value.

The repository's identity is checked by name and ID before the sync and by ID after it. The tags (names
and peeled commits) are listed through GitHub's API by the repository's ID, because renaming
repositories needs different permissions from pushing tags: someone who can only rename could swap two
names during a sync. Git fetches objects by name, and each release must be the commit the listing
gives for its tag. The listing is all or nothing: a repository with more than 5,000 tags is refused,
and a partial or failed listing is retried, never used. A yank tag counts by name, whatever it points
at; a release tag that does not point at a commit is refused, along with its other spelling.

Maintainer blocks are applied and pushed before anything is read from the package's repository, so no
upstream failure delays a takedown.

Every sync issue ends in a terminal state:

| Outcome | Action |
|---|---|
| Rejected | Closed with the reason |
| No-op | Closed after confirming the desired state is already on the index branch |
| Changed | Closed after the push succeeds |
| Transient failure | Left open for the next drain, up to a fixed number of attempts, then rejected |

A push that succeeded but whose issue failed to close resolves as a no-op on the next drain.

## 6. Yanking

- The author pushes a tag `yank/v1.2.0`. The next sync sets `yanked: true` on that version.
- Deleting the tag unyanks it. An unyank happens only after a complete, successful tag listing from the
  verified repository.
- Authority is the same as for publishing: the ability to push tags to the repository. Yanks and
  unyanks get the same repository checks as appends.
- Only `yank/<tag>` for the exact tag a version was indexed from counts; other spellings are reported
  and ignored.
- Maintainers override authors through `blocked.txt` in the index repository: a listed package is
  frozen, and a listed version stays yanked and is never added. This is the takedown path; lines are
  still never removed.

## 7. Resolution

Requests are routed by selector first:

- **A SemVer request** (`"^1.2"` or `{ version }`) for an indexed package resolves only among that
  package's non-yanked index versions.
- **`tag`, `branch` and `commit` selectors,** and `{ git }` with no selector (the remote default
  branch), resolve directly against Git.
- **Unindexed packages** resolve directly against Git. A package counts as unindexed only after a
  successful index refresh shows it is absent.
- **A `git` URL** is allowed only in the root manifest, like `path`. It is transport only: it changes
  where the selected commit is fetched from, never which commit is selected. An indexed package's
  commit and tree hash are verified whatever the transport. Two different transports for one package
  name are an error.
- **When an indexed SemVer request and a direct-Git selector name the same package,** the single chosen
  revision must satisfy both and match the indexed commit and tree hash. Otherwise it is a source
  conflict.

The client's index:

- A Git clone of the index repository lives in the package cache.
- It is fetched only on a fresh resolution (a lock miss or `--update-lock`), fast-forward only, so a
  rewritten index history is detected.
- A failed or unreadable index is an error for `github.com/...` names, never a reason to fall back to
  Git. Names on other hosts never need the index.
- Lookups are local, so they reveal no package names to any server.

Direct Git:

- Tags are listed with the remote's ref advertisement (`ls-remote`), with no clone.
- Annotated tags are peeled. The fetched commit is verified against the selected ref.

The resolver keeps its current algorithm: one revision per package, the highest version satisfying
every request, no backtracking. Its candidates and dependency edges now come from the index for indexed
packages.

## 8. Installation and Locked Builds

- **Sources:** the package store holds bare repositories. Only selected commits are fetched, shallowly.
  - For a fresh indexed resolution, the tag's peeled commit must equal the index commit. This catches
    moved tags and commits served from other repositories in a fork network.
  - After fetching, the client verifies the tree hash, that the manifest `name` equals the requested
    name, and that the manifest's dependencies match the index line.
- **Installs:** they are immutable, keyed by package and revision, written as raw blobs (section 4)
  into a staging directory and renamed into place.
- **Locked builds** never open the index. With the source installed and verified, they build without
  any Git or network access.
- **Cold locked installs** (a fresh CI runner, for example):
  - The client fetches the locked commit by SHA and verifies its tree hash against the lockfile.
  - If the server refuses fetching by SHA, it fetches the recorded tag and requires its peeled commit to
    equal the locked commit.
  - A moved tag never substitutes new bytes. A deleted tag does not prevent recovery while the commit
    is still available.
- **Yank warnings:** a locked build warns about a yanked locked version only when the local index copy
  already records the yank. An index refresh reports newly yanked versions that the lockfile uses.

## 9. Private Packages

Private and self-hosted packages are never indexed:

- They resolve through direct Git with the user's Git credentials: credential helpers for HTTPS, and
  the SSH agent for SSH.
- The URL used for transport is kept separate from the canonical name. A root manifest `git` URL,
  including SSH, is the URL actually fetched from.

## 10. Lockfile v3

Lockfile v3 adds these fields to each package:

- `version`
- `tag`: the exact tag, for example `v1.2.0`
- `source_type = "index"`, alongside `git` and `path`
- the tree hash scheme

It keeps `url`, `revision`, `tree_hash`, `requests`, dependency edges keyed by alias, and path
dependencies relative to the lockfile.

## 11. Existing Defects Fixed First

These exist today and are fixed in phase 1:

- The directory hash can collide: file contents are not length-prefixed. It also ignores file modes.
- A dependency's manifest `name` is never compared with the name it was requested under.
- Owner and repository names are case-sensitive, so `Acme/Http` and `acme/http` become two packages.
- Every URL is canonicalized to HTTPS before fetching, so SSH and other user-specified remotes are
  never used.
- The manifest parser discards `[package].version`.
- A lock hit still opens the repository and checks the commit out.

## 12. Build Order

1. **Correctness and formats.** This is the only phase that must land before 0.1.0, because it fixes
   formats that published packages will depend on.
   - the canonical tree hash and raw-blob installs;
   - the manifest name check, lowercase names, and `version` parsing;
   - transport URLs kept separate from identity;
   - `ls-remote` tag listing and a bare, shallow store with peeled-commit checks;
   - the locked fast path and cold locked installs;
   - lockfile v3.
2. **Client index read path.** Clone and refresh the index, resolve through it, handle yanks, add
   `taro package describe`.
3. **Index repository and sync bot.** `taro publish`, yank tags, and repo-ID pinning.

Later:

- a scheduled sync, so a plain `git push --tags` publishes;
- monorepo paths;
- a static search page generated from the index;
- fetching individual index files over HTTPS;
- a backtracking resolver;
- an SDK-shipped index checkpoint;
- source snapshots.

## 13. Alternatives Considered

- **Scoped `scope/package` names with publishers tracked by GitHub account.** These decouple names
  from repositories, but someone has to allocate scopes and manage publishers: the hosted authority
  this design avoids.
- **Publishing by pull request to the index.** This needs `pull_request_target`, which is prone to
  injection, and gives authors tokens. It also asks the bot to verify submitted data that it can
  derive itself.
- **A checksum transparency log,** as in Go. Append-only index history, fast-forward-only clients and
  the peeled-commit checks give most of the tamper evidence without running a log.
- **A hosted registry** with an upload API and blob storage. It would make sources survive deleted
  repositories, at the cost of the infrastructure this design rules out.
