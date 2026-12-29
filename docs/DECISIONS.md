# Decision records

One record per owner decision.  The full statement, the alternative that was
refused and the rows it changes are in §4 of the
[WS-VM plan](planning/ODO_VMM_WORKSTREAM_PLAN.md); this file records what was
chosen, whether it was the plan's default, and what holds the project to it
today.  A new or reopened decision gets a row here in the pull request that
acts on it.

D1 to D17 were decided by the owner on 2026-11-30, before this repository was
started afresh; the restart changed none of them.  D18 to D20 were decided on
2026-12-23, on the recommendation the
[memory plan](planning/ODO_MEMORY_PLAN.md) sets out, and D21 and D22 on 2026-12-24.
D23 was decided on 2026-12-25, D24 to D31 on 2026-12-26, D32 on 2026-12-28, and D34 and D35 on 2026-12-29.
"Held by" names a gate or theorem that exists, or the phase that will add one.

| ID | Question | Decided | Plan's default? | Held by |
|---|---|---|---|---|
| D1 | Where the kernel runs | EL2 with the host extensions (`E2H = 1`); guests in EL1&0 under a second stage | yes | VM5 (seLe4n WS-VZ) |
| D2 | How proved cores are built | Written in Lean, compiled and linked into the Rust components; confirmed by measurement in VM2.8: 44.0 instructions a call against 34.8 written in Rust, within the budget of 16 more | yes | the build of `odo-core-decode` and its budget in Tier 3; `CLAUDE.md` states the form |
| D3 | The kernel's hypervisor interface | A seLe4n-native interface, designed whole before any operation | no | VM5.10 |
| D4 | The guest address space object | A new object kind beside `vspaceRoot` | yes | VM6.2 |
| D5 | W^X and guest memory | Native W^X unchanged; guest memory is never executable natively and never in two guests unless a shared region says so | yes | VM6.5 |
| D6 | Guest physical address width | 39 bits, a three-level second stage | yes | VM6.2, VM6.9 |
| D7 | What the kernel handles without the monitor | Virtual timer, `WFI`, list-register refill, lazy FP/SIMD; nothing else | yes | VM7 to VM9 |
| D8 | The exit message | Syndrome, faulting address and the named register's value in one message; one register and a program-counter advance in the reply | yes | VM5.10, VM8 |
| D9 | Threads in a monitor | One handler per VCPU; shared state in one passive server per VM | yes | VM10.4, VM12 |
| D10 | How much of a guest a backend sees | A restricted pool; all guest RAM only by a VM's opt-in in the manifest | yes | VM11.2, VM15 |
| D11 | Kernel shortcuts for I/O | Doorbells and virtual interrupt line capabilities, both built up front | no | VM8.5, VM9.8 |
| D12 | Devices that master the bus | None to a guest until VM4.9 confirms on hardware that the inbound window confines it | yes | VM4.9, VM11.2 |
| D13 | Cryptography | SHA-256 only, as a proved core; no signature code | yes | VM11.9 |
| D14 | Speculation | Branch-predictor hardening between domains; optional dedicated cores; cache timing stays a documented channel | yes | VM9.9 |
| D15 | The guest's board | A small fixed Odo virtual board, described by a generated device tree | yes | VM12 |
| D16 | Repository rules | seLe4n's contributor rules where they apply; no `sorry` or `axiom`, by a Lean audit | yes | `CLAUDE.md`; `tests/AxiomAudit.lean`; `scripts/check_identifier_naming.py` |
| D17 | Dependencies | As few as possible, none where possible | yes | `scripts/check_dependency_policy.py` |
| D18 | Allocation | Grants at boot, VM create and VM destroy; fixed slot pools; an optional region heap per component for setup and control work; none on a guest exit or an I/O path, and no global allocator | yes | `scripts/check_no_allocation.py`; MM4.5 and MM5.3 add the gates for the exit path and the heap |
| D19 | Cada, called Topomalloc when this was decided | Its proved, kernel-independent allocator cores are a first-party dependency pinned to one commit; the general-purpose heap it had then is never linked | yes | `scripts/check_dependency_policy.py` names the crates, the library and the commit; `tests/ModuleAudit.lean` keeps Odo's modules to that library |
| D20 | Guest RAM blocks | 2 MiB blocks before the first guest boots | yes | VM6.11 to VM6.13 (seLe4n WS-VZ) |
| D21 | The isolation theorem | One theorem from a VM down to the kernel, applying seLe4n's and Cada's own theorems, so the allocator is included; no restated kernel model and no assumed kernel property | added by the owner | MM2.6, VM11.11, VM20.2 |
| D22 | Guest debug exceptions | They stay in the guest: a guest kernel's `BRK` goes straight to it.  Debugging a VM from outside is opt-in, per VM, in the manifest | no | `Odo.Spec.Exit.kindOf_eq_debug_iff`; VM7.3 and VM11.2 (seLe4n, X12) |
| D23 | Gzip kernels | Lean-gz's proved gzip decoder is a first-party dependency pinned to one commit, as Cada is (D19); of its crates Odo may use `lean-gz` alone | added by the owner | `scripts/check_dependency_policy.py` names the crate, the library and the commit; `tests/ModuleAudit.lean` keeps a specification to what Lean-gz specifies; `tests/TheoremSurface.lean` restates its promises |
| D24 | Booting a distribution's disk image | lean-boot, a first-party UEFI firmware that runs inside the guest: guest code, loaded as a file and pinned by commit and SHA-256; none of its code is linked, the monitor has no service for it, and no theorem rests on it | added by the owner | `scripts/check_guest_firmware.py` checks the commit, the hash, the build and that Odo's loader takes the image; `scripts/check_dependency_policy.py` refuses its crates and its Lean library |
| D25 | A manager that restarts | It rebuilds its block trees from what the kernel says of the untypeds it still holds, never from a record of its own, and the VMs keep running.  Cada's `from_all_blocks` checks the blocks; if it refuses them, that reserve is revoked and starts fresh.  No isolation theorem rests on the rebuild.  A small supervisor, separate from the initialiser, starts the manager again | added by the owner | the memory plan's §4.8 and MM6.5 (Cada, Y14; seLe4n, X17) |
| D26 | Odo's license | MIT, from version 0.1.42; earlier versions stay under GPL-3.0-or-later.  seLe4n's user-space crates are MIT too (its v0.37.200); its kernel and proofs stay GPL-3.0-or-later, so what is built from `OdoSystem` must meet the GPL's terms as well | added by the owner | `LICENSE`, `rust/Cargo.toml` and each file's SPDX line |
| D27 | Devices of a guest whose kernel lacks restricted pools (Debian 13, Fedora 45) | A window of 36 MiB (first 68 to 70) at the bottom of its RAM, set in its device tree; the stock kernel copies through its own bounce buffer there, and a backend maps nothing else | yes | VM15.4, VM16.15 |
| D28 | A desktop | In the first release: several VMs in windows on one screen, with one keyboard and mouse.  The display driver, the screen service and the input service are separate components; no guest is given the graphics processor. | no | VM16.17 to VM16.25, VM17.8 to VM17.10; the [desktop plan](planning/ODO_DESKTOP_PLAN.md) |
| D29 | USB and Ethernet on a machine with a desktop | Native drivers of Odo's own.  The two share one window onto memory, so no guest holds either there; elsewhere D12 stands | yes | VM17.1, VM17.7 to VM17.10 |
| D30 | Where the USB, Ethernet and SD card drivers live | In one first-party repository of their own, odo-drive, as libraries that know neither Odo nor seLe4n, for kinds of controller and not for one board; it has since gained drivers for NVMe disks, serial ports and random numbers; Odo pins one commit and keeps the policy | yes | X20; `scripts/check_dependency_policy.py`, when VM16.5 adds the pin |
| D31 | Running guests before seLe4n can | The monitor is built against a small test-only stand-in for the kernel at EL2, `odo-bench`, under QEMU.  `unsafe` may live in that crate too.  It is in no release, and no claim about isolation rests on it.  It also boots a distribution's own Linux kernel, a file pinned by its hash of which nothing is linked | yes | `scripts/run_test_bench.sh`; `scripts/run_linux_guest.py`; `scripts/check_unsafe_census.py` |
| D32 | NVMe disks | In the first release, on the external connector, beside the SD card.  The release waits for a test on a real board that the connector's bridge confines the disk; if it does not, the question comes back to the owner.  On a board that has an SMMU, that may confine the disk instead | no | VM4.9, VM17.12, VM17.14, VM21.1; X20 |
| D33 | Where SHA-256 lives | In a repository of its own, Lean-sha256, which lean-boot uses too.  It is a first-party dependency pinned to one commit, as Lean-gz is (D23); of its crates Odo may use `lean-sha256` alone | added by the owner | `scripts/check_dependency_policy.py` names the crate, the library and the commit; `tests/ModuleAudit.lean` keeps a specification to what Lean-sha256 specifies; `tests/TheoremSurface.lean` restates its theorems |
| D34 | USB disks | In the first release, beside the SD card and NVMe disks; the release waits for them and their test on a real board.  A USB disk reaches no memory by itself, so it is the one for a disk that nobody has to trust | no | VM17.13, VM21.1; X20 |
| D35 | Who has the Raspberry Pi 5's debug port | Odo's console, for good, in a release build: seLe4n may print there while it boots and stops for good before the port is given to Odo, so later kernel errors are not shown there.  In a debug build, an option, seLe4n keeps the port and Odo's console uses another PL011 | added by the owner | VM10.9, VM16.1; X21 |
