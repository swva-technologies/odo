<!-- SPDX-License-Identifier: MIT -->
# Odo

[![version](https://img.shields.io/badge/version-0.4.14-blue)](CHANGELOG.md)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

Odo is a virtual machine monitor for the
[seLe4n](https://github.com/swva-technologies/seLe4n) microkernel, written in Rust
and formalized in Lean 4.  It runs as an unprivileged seLe4n userspace
component, one monitor per guest, and is designed for two things: **security**
(a small, proved trusted computing base with no third-party code) and
**performance** (allocation-free, `no_std` hot paths on the Raspberry Pi 5).

| | |
|---|---|
| Version | `0.4.14` |
| Kernel | seLe4n, pinned by commit |
| Memory allocators | [Cada](https://github.com/swva-technologies/cada)'s proved cores, pinned by commit; its slot pool is linked |
| Gzip decoder | [Lean-gz](https://github.com/swva-technologies/lean-gz)'s proved core, pinned by commit; it unpacks a guest's kernel |
| SHA-256 | [Lean-sha256](https://github.com/swva-technologies/lean-sha256)'s proved core, pinned by commit; it checks the files a guest starts with |
| Guest firmware | [lean-boot](https://github.com/swva-technologies/lean-boot), UEFI firmware that runs inside a guest, pinned by commit and SHA-256; loaded as a file, never linked |
| First hardware target | Raspberry Pi 5 (BCM2712, Cortex-A76, GIC-400); emulated by [rpi5_machine](https://github.com/hatter6822/rpi5_machine) |
| Toolchains | Lean `4.37.1`, Rust `1.94.1`, target `aarch64-unknown-none-softfloat` |
| Third-party dependencies | none |
| Status | The first proved core is linked into Rust and measured, the guest architecture is specified, and the runtime for Odo's own programs is written as far as it can be before seLe4n can start them; a system's description, the manifest, is specified, and its validator and the hash that names each image are proved (WS-VM phase VM11); which program owns which memory is specified and proved over Cada's allocator (WS-MM phase MM2); the monitor's first cores, which read a guest's exit, check its memory accesses, answer its trapped registers and power calls, hand it exceptions, place its kernel in memory, describe its board to it, keep the state of its interrupts, choose which one a processor sees next, keep its physical timer, answer a virtio device's registers, take buffers from its queues, pass on its first messages, judge a disk's requests, find a guest's sectors on a disk that several share, say which guest a frame reaches and where a socket's packet goes, and say what a guest's screen, keyboard and pointer do, are proved; the monitor runs a small guest under QEMU, with its timers and interrupts, and boots Ubuntu's own Linux kernel with four processors, a disk, a screen, a keyboard and a pointer, alone and as two guests side by side, in windows, on one disk and with a network and sockets between them, holds a guest and lets it go on without a tick lost, and starts one again that crashed while the other runs, once its watchdog says so, each as the manifest describes it, and boots Ubuntu 24.04, Debian 13 and Fedora 45 from the distributions' own disk images, where a test logs in over the guest's console, finds the time and random numbers, and finds a UEFI variable again after a restart, and answers a guest that attacks every device as the specifications say, while one beside it notices nothing, and lets a person at one terminal type to one guest after another, with nothing on it that a guest can pass off as another's, on a test bench that stands in for the kernel, and nothing runs on seLe4n yet; see [`docs/REGISTERED_DEBT.md`](docs/REGISTERED_DEBT.md) |

## How Odo is built

Every component that decides on guest-controlled data is a **proved core**,
written in Lean and linked into the Rust components, the way seLe4n builds
its kernel.  Each has a directory under `Odo/`, such as `Odo/Decode/`:

1. a **specification** (`Spec.lean`) states what the component must do;
2. the **core** (`Impl.lean`) is the code that runs: total and
   allocation-free;
3. a **refinement proof** (`Refinement.lean`) shows the core meets its
   specification;
4. the **theorems** (`Theorems.lean`) are what else is proved, such as the
   invariants the specification keeps.

Rust carries everything else: the runtime, the drivers and the run loops.
The first core decodes the syndrome of a guest's data abort
(`Odo/Decode/Impl.lean`).  It links against nothing, not even Lean's runtime,
and runs on the bare-metal target.

## Layout

```
Odo.lean, Odo/            Lean: the prelude, a directory per component, System
tests/                    Lean audits: axioms, imports, compiled code, cited theorems, names; test vectors
rust/                     Cargo workspace: types, the cores' Rust faces, their test program
firmware/                 the pin of the firmware a guest can boot with
examples/                 a system description in its source form
scripts/                  tiered test scripts, gates, setup, git hooks
docs/                     spec, threat model, debt register, claims, planning
```

Lean proofs contain no `sorry` and rest on no axiom beyond Lean's three
standard ones, which the build itself checks (`tests/AxiomAudit.lean`).  Every
gate is tested against a change that breaks what it checks
(`scripts/test_gates.py`).

## Quick start

```bash
./scripts/setup_env.sh        # elan + Lean toolchain, Rust check, git hooks
./scripts/test_smoke.sh       # hygiene, build, proofs, axiom audit, tests
./scripts/test_full.sh        # + the aarch64 target build, run under QEMU
```

See [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) for the workflow and
[`CLAUDE.md`](CLAUDE.md) for the project rules.

## License

MIT.  See [`LICENSE`](LICENSE).  Versions up to 0.1.41 were released under GPL-3.0-or-later.

The seLe4n crates that `odo-rt` links, `sele4n-types`, `sele4n-abi` and `sele4n-sys`, are MIT
too, from the pinned commit on.  The seLe4n kernel, its proofs and its other crates are
GPL-3.0-or-later.  The Lean library `OdoSystem` imports the kernel's model, so what is built
from it and given to others must meet the GPL's terms as well.
