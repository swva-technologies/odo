<!-- SPDX-License-Identifier: GPL-3.0-or-later -->
# Odo

[![version](https://img.shields.io/badge/version-0.1.1-blue)](CHANGELOG.md)
[![license](https://img.shields.io/badge/license-GPLv3%2B-green)](LICENSE)

Odo is a virtual machine monitor for the
[seLe4n](https://github.com/hatter6822/seLe4n) microkernel, written in Rust
and formalized in Lean 4.  It runs as an unprivileged seLe4n userspace
component, one monitor per guest, and is built for two things: **security**
(a small, proved trusted computing base with no third-party code) and
**performance** (allocation-free, `no_std` hot paths on the Raspberry Pi 5).

| | |
|---|---|
| Version | `0.1.1` |
| Kernel | seLe4n, pinned by commit (Lean model and Rust crates) |
| First hardware target | Raspberry Pi 5 (BCM2712, Cortex-A76, GIC-400); emulated by [rpi5_machine](https://github.com/hatter6822/rpi5_machine) |
| Toolchains | Lean `4.28.0`, Rust `1.94.1`, target `aarch64-unknown-none-softfloat` |
| Third-party dependencies | none |
| Status | Foundations complete (WS-VM phase VM1); no guest runs yet; see [`docs/REGISTERED_DEBT.md`](docs/REGISTERED_DEBT.md) |

## How Odo is built

Every component that parses or decides on guest-controlled data is a
**proved core**: a pure, allocation-free, `no_std`, `#![forbid(unsafe_code)]`
Rust crate (`rust/odo-core-*`) with three Lean counterparts:

1. a **specification** (`Odo/Spec/`) stating what the component must do and
   the invariants it keeps;
2. an **extracted model** (`Odo/Extracted/`) that follows the Rust control
   flow step for step;
3. a **refinement proof** (`Odo/Refinement/`) that the model meets the spec.

The Rust crate and the Lean model are both executed against one shared
conformance fixture (`tests/fixtures/`), so the code and the model cannot
drift apart unobserved.  `odo-core-guestmem`, the guest-physical memory map,
is the worked example.  `Odo.System` composes Odo with the seLe4n kernel model.

`unsafe` is confined to one crate, `odo-rt`, the runtime between seLe4n and
safe Rust.  Lean proofs contain no `sorry` and rest on no axiom beyond Lean's
three standard ones, which the build itself checks (`tests/AxiomAudit.lean`).
Every gate is itself
tested against a change that breaks what it checks (`scripts/test_gates.py`).

## Layout

```
Odo.lean, Odo/            Lean: Prelude, Spec, Extracted, Refinement, System
tests/                    Lean test executables, axiom audit, shared fixtures
rust/                     Cargo workspace (odo-types, odo-core-*, odo-rt, odo-vmm)
scripts/                  tiered test scripts, gates, setup, git hooks
docs/                     spec, threat model, debt register, claims, planning
```

## Quick start

```bash
./scripts/setup_env.sh        # elan + Lean toolchain, Rust check, git hooks
./scripts/test_smoke.sh       # hygiene, build, proofs, axiom audit, tests
./scripts/test_full.sh        # + the aarch64 target image
```

See [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) for the workflow and
[`CLAUDE.md`](CLAUDE.md) for the project rules.

## License

GPL-3.0-or-later.  See [`LICENSE`](LICENSE).
