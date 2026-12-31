# CLAUDE.md — Odo project rules

> `AGENTS.md` points here; rules live only in this file.  These rules bind
> every contributor, human or agent.  `docs/DEVELOPMENT.md` is the how-to.

## What this project is

Odo is a virtual machine monitor for the seLe4n microkernel, written in Rust
and formalized in Lean 4, focused on security and performance.  It runs as a
seLe4n userspace component.  First hardware target: Raspberry Pi 5.
Lean 4.37.1 toolchain, Lake build system, version 0.4.14.

> The line above is a version site (`scripts/version_sync.py`); keep the
> phrase `Lake build system, version <x.y.z>` intact on one line.

## This file holds durable rules only

No workstream status, history or measurements here.  Status and debt go in
`docs/REGISTERED_DEBT.md`; the per-version narrative in `docs/changelog/`;
plans in `docs/planning/`.

## Dependencies: none

- **No third-party code.**  The Rust workspace depends only on in-tree crates
  and seLe4n's `sele4n-types` / `sele4n-abi` / `sele4n-sys`; Lean depends
  only on core, `Std` and seLe4n.  Decision D19 adds Cada's proved allocator
  cores (`cada-pool`, `cada-tree`, `cada-heap` and the Lean library `Cada`),
  D23 adds Lean-gz's proved gzip decoder (`lean-gz` and the Lean library `LeanGz`),
  and D33 adds Lean-sha256's proved hash (`lean-sha256` and the Lean library `LeanSha256`),
  each at the one commit the gate names.  Write the small thing yourself (prefer
  `core::*`).  `scripts/check_dependency_policy.py` enforces this from
  `cargo metadata` and `lake-manifest.json`.
- **seLe4n is pinned to one commit** in `lakefile.toml`, and any Rust crate
  that uses seLe4n's crates pins the same one; the gate fails if they differ.
- **Guest firmware is a file, never code of ours** (decision D24).  lean-boot is pinned
  in `firmware/lean-boot.json` and checked by `scripts/check_guest_firmware.py`.  Link
  none of it, give it no service or call of its own in the monitor, and rest no theorem on
  it.  Report its faults to the maintainer; do not work around them here.
- Build-time tooling (Python 3 standard library, shellcheck, Miri, and
  the device tree validator that `scripts/check_device_tree.py` pins by hash)
  never links into Odo.  Nor does what the test bench boots, files pinned by hash: the Linux
  kernel and its drivers in `guests/linux.json`, distributions' disk images in
  `guests/distributions.json`.

## Versioning (every PR after v0.1.0 bumps the patch version)

- Canonical source: `version` in `lakefile.toml`.
- Bump: `scripts/version_sync.py bump <x.y.z>`.  It writes
  `docs/changelog/entries/v<x.y.z>.md` with its `## v<x.y.z> — <summary>`
  heading; replace the placeholder.
- **Changelog entries are short and one file each.**  At most ten lines,
  heading included: what changed, and what a reader or contributor must now do
  differently.  Details stay in the PR.  A PR never edits `CHANGELOG.md`, which
  is an index; when the minor version moves on, `bump` folds the closed
  series' entries into one archive file.  Gate:
  `scripts/changelog_entries.py --check` (Tier 0).
- Gate: `scripts/version_sync.py check` (Tier 0, pre-commit).  Sites are the
  `SITES` table in that script; add a site there.

## Pull requests are stacked

- **While a PR is open, a new one stands on it.**  Merge the newest open PR's branch into yours, take the
  version after it, open yours with that branch as its base, and say in the body which PR it stands on.
  Two PRs on `main` always conflict, in the version sites.
- The maintainer merges from the bottom up, with merge commits, never a squash.  An upper PR's head commit
  then stays as it is, so its checks stay valid.
- If a lower PR gets a new commit, merge it into those above.  When it has merged, the base of the
  next one becomes `main`; set it if GitHub has not.

## Build and validate

```bash
./scripts/setup_env.sh          # toolchains + git hooks
source ~/.elan/env && lake build                  # Lean default targets
(cd rust && cargo build --workspace)              # Rust, host
./scripts/test_fast.sh          # Tier 0+1: hygiene + build + axiom audit
./scripts/test_smoke.sh         # Tier 0-2: + tests, and the gates' own tests
./scripts/test_full.sh          # Tier 0-3: + aarch64 build, run under QEMU
```

- Run at least `test_smoke.sh` before any PR; `test_full.sh` after any change
  under `rust/` or to a proof.  A tier stops at its first failure;
  `--continue` collects all of them.
- **Always `cd rust/` before cargo.**  `rust-toolchain.toml` applies only
  there.  Host builds strip every `#[cfg(target_os = "none")]` item, so Tier
  3 (the real target) is not optional for `rust/` changes.
- **Before committing a `.lean` file, build its module by name**
  (`lake build Odo.GuestMem.Spec`); the default target builds only what its
  roots import.  The pre-commit hook does this; never bypass it with
  `--no-verify`.

## Proofs

- **No `sorry`, no `axiom`, no `native_decide`.**  `warningAsError` fails a
  `sorry`; `tests/AxiomAudit.lean` fails the build if any `Odo` declaration
  depends on anything beyond `propext`, `Classical.choice`, `Quot.sound`.
- **Every proved core is written in Lean and linked into Rust** (decision
  D2).  The core is its unit's `Impl`, and `rust/odo-core-<x>` is only its safe
  Rust face.  Never write a second implementation of a core in Rust, or a
  hand-written Lean model of Rust code.
- **One directory per thing specified, a unit** (`Odo/<X>/`, or `Odo/System/<X>/`
  if it needs seLe4n), with up to four files: `Spec` (types, definitions,
  statements), `Impl` (the code that runs), `Refinement` (the proof that `Impl` is
  `Spec`, with its lemmas) and `Theorems` (all else that is proved).  Leave out an
  empty one.  `Spec` imports only `Spec`; `Impl` and `Refinement` import those three;
  **only `Theorems` imports `Theorems`**.  What ships is in `Impl`, and a definition in
  `Refinement` or `Theorems` is `noncomputable`.  Past about 2,000 lines a file becomes
  a directory of its name, and the plain file only imports.
  `tests/ModuleAudit.lean` and `tests/CompiledCode.lean` check this.
- **What is proved is what runs.**  No `implemented_by` and no `extern` in Odo;
  `tests/CompiledCode.lean` refuses both.
- **A core stands alone.**  It takes and returns machine words, is total on
  every input and allocates nothing.  `rust/core-build` links it by
  itself and fails if it refers to any other symbol or reads a constant that
  Lean's module initialiser sets (make such a definition
  `@[inline]`, or turn off `compiler.extract_closed` in the module).
- **A core comes with vectors.**  `tests/<X>Vectors.lean` prints the
  specification's answers, and `odo-core-image` replays them against the
  linked code on the host and on the target, within an instruction budget.  A
  Rust face that calls its core more than once for an answer also replays whole
  inputs, and the linked functions stay private to it.
- **Only `Odo.System` imports seLe4n.**  Keep `Odo` kernel-independent.
- `autoImplicit` is off and every public declaration has a docstring.

## Rust

- **`unsafe` lives in four places only**: a core's Rust face, to declare the
  linked function; `odo-core-image`, the bare-metal test program; `odo-bench`,
  the test bench that stands in for the kernel (D31) and is part of no release; and
  the runtime crate `odo-rt`, in its entry and its shared-memory modules
  (`scripts/check_unsafe_census.py`).  The workspace denies
  `unsafe_code`, every `unsafe` block carries a `// SAFETY:` comment, and every
  other crate adds `#![forbid(unsafe_code)]`.
- **What a guest or another domain chose is `Untrusted<T>`** (from
  `odo-types`).  Only a core's Rust face and `odo-bench` may depend on `odo-untrusted` and open
  one; the dependency gate lists them.
- **No panics on guest-controlled data.**  Return `Result<_, OdoError>`;
  use `checked_*` arithmetic and `TryFrom`; `unwrap` is denied outside tests.
  Release builds keep overflow checks on.
- **No allocation on a guest exit or an I/O path** (decision D18).  Crates are
  `no_std` without `alloc`, and there is no `#[global_allocator]`.  Data-path
  state uses capacities fixed at start (const generics, slot pools).  Only
  setup and control code may use a component's region heap, and it receives
  the heap as a `&mut` argument.  The design is `docs/planning/ODO_MEMORY_PLAN.md`.
- Clippy runs with `-D warnings` on the host and on the target.

## Key conventions

- **Typed identifiers**: `VmId`, `VcpuId`, `Ipa` are wrappers in both
  languages, never bare integers.
- **Deterministic semantics**: every transition returns an explicit success
  or error; no hidden failure paths.
- **Internal-first naming**: identifiers and file names describe semantics.
  Workstream and phase IDs (`WS-VM`, `VM3.2`) appear only in docs, commit
  messages and CHANGELOG, never in an identifier or path.
- **Deferrals are registered**: no aging in-source TODO.  Every deferred
  item is a row in `docs/REGISTERED_DEBT.md`; the source comment cites it.
- **Retired code is removed** in the same change that supersedes it.
- **Implement the improvement**: when code and its documentation disagree and
  the documentation describes the better state, fix the code; never weaken
  the documentation to match.

## Writing gates

- Gates read code or tool output (`cargo metadata`, Lake's manifest, the Lean
  environment), never comments, docstrings or Markdown.
- Use the real tool; do not hand-parse a format that has one.
- A gate that cannot classify something fails closed.
- Test a gate by breaking the relation it checks and confirming it fails.

## Documentation rules

When behaviour, theorems or status change, update in the same PR:
`README.md`, `docs/spec/ODO_SPEC.md`, `docs/CLAIM_EVIDENCE_INDEX.md` (if a
claim changes), `docs/THREAT_MODEL.md` (if a trust boundary changes),
`docs/REGISTERED_DEBT.md`, and `docs/DEVELOPMENT.md` (if a command changes).

## Plans

Under `docs/planning/`, phase and sub-task numbers are execution order, with
no backward dependencies; a transition goes live only with (or after) the
proofs that cover it.

## Session URL hygiene

Never put a `https://claude.ai/code/session_*` URL in a commit, PR, issue,
document or source file.  Cite a document, PR number or commit SHA instead.

## Vulnerability reporting

If you find a possible vulnerability (guest escape, cross-VM leak, a spec gap
creating false assurance, a CI weakness), stop and report it to the
maintainer immediately; see `SECURITY.md`.  Do not silently fix it.
