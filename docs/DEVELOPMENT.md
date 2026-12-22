# Developing Odo

The rules are in [`CLAUDE.md`](../CLAUDE.md); this is the how-to.

## 1. Setup

```bash
./scripts/setup_env.sh
```

Installs elan and the Lean toolchain in `lean-toolchain` from GitHub release
archives (Linux x86_64 and aarch64; each verified by SHA-256 before use, so
bumping the toolchain means updating the hashes in the script; needs `curl`
and `unzip`), checks that `rustup` is present (the Rust toolchain,
components and `aarch64-unknown-none-softfloat` come from
`rust/rust-toolchain.toml` on first use), and installs the git hooks
(`core.hooksPath = scripts/git-hooks`).  The first `lake build` clones seLe4n
into `.lake/packages/`.

## 2. Tiers

| Script | Tiers | Contents |
|---|---|---|
| `test_tier0_hygiene.sh` | 0 | version sync, dependency policy, file names, shellcheck, rustfmt |
| `test_tier1_build.sh` | 1 | `lake build`, `OdoSystem`, axiom audit, theorem surface, import graph, cargo build, clippy, identifier names |
| `test_tier2_conformance.sh` | 2 | `cargo test`, Lean conformance executables, `test_gates.py` |
| `test_tier3_target.sh` | 3 | aarch64 release image, target clippy |
| `test_fast.sh` | 0–1 | |
| `test_smoke.sh` | 0–2 | minimum before a PR |
| `test_full.sh` | 0–3 | after any `rust/` or proof change |

Every script accepts `--continue` to run past failures and `--lane hygiene`,
`--lane lean` or `--lane rust` to run one lane; CI runs one job per lane.

`scripts/test_gates.py [lane]` plants a violation for each gate in a copy of
the tree and requires the gate to report it.  A new gate gets a case in its
`CASES` table.

## 3. Adding a proved core

For a component `foo` (say, a virtqueue parser):

1. `rust/odo-core-foo/`: `#![no_std]`, `#![forbid(unsafe_code)]`,
   `[lints] workspace = true`, depends on `odo-types` only.  Add it to
   `members` and `[workspace.dependencies]` in `rust/Cargo.toml`.
2. `Odo/Spec/Foo.lean`: the specification and its invariants, with proofs.
3. `Odo/Extracted/Foo.lean`: a model following the Rust control flow.
4. `Odo/Refinement/Foo.lean`: model refines spec; invariants carried over.
   Import all three from `Odo.lean`.
5. `tests/fixtures/foo_conformance.txt`, run by
   `rust/odo-core-foo/tests/conformance.rs` and by a Lean executable
   `tests/FooConformance.lean` (a `[[lean_exe]]` in `lakefile.toml`, added to
   `defaultTargets` and to `test_tier2_conformance.sh`).
6. Add the claim to `docs/CLAIM_EVIDENCE_INDEX.md`, restate the theorems it
   cites in `tests/TheoremSurface.lean` and the component to
   `docs/spec/ODO_SPEC.md` §2.

`odo-core-guestmem` is the reference example.

## 4. Bumping seLe4n

Change the commit in **both** `lakefile.toml` (`[[require]] rev`) and the
three `sele4n-*` entries of `rust/Cargo.toml`, then run `lake update seLe4n`
and `(cd rust && cargo update -p sele4n-types -p sele4n-abi -p sele4n-sys)`.
`scripts/check_dependency_policy.py` fails until all four agree.

## 5. Versioning

```bash
python3 scripts/version_sync.py bump 0.1.1
python3 scripts/version_sync.py check
```

Then add the `CHANGELOG.md` entry.

## 6. Running on the emulated Pi 5

[rpi5_machine](https://github.com/hatter6822/rpi5_machine) provides the
`raspi5b` QEMU machine the seLe4n kernel boots on; Odo runs on it once
seLe4n exposes virtualization (see `docs/REGISTERED_DEBT.md`).
