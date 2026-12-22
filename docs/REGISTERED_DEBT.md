# Registered debt

The single home for Odo's workstream index and every deferred item.  A
source comment that defers work cites a row here by its title.

## Workstream index

| ID | Title | Status | Plan |
|---|---|---|---|
| WS-VM | The Odo VMM | VM1 (foundations) closed at v0.1.1; next is VM2 (the verification pipeline) | [`ODO_VMM_WORKSTREAM_PLAN.md`](planning/ODO_VMM_WORKSTREAM_PLAN.md); decisions in [`DECISIONS.md`](DECISIONS.md) |

## Needs from outside Odo

The plan's §7, with where each one stands.

| Item | Where | State | Owner | Needed by |
|---|---|---|---|---|
| X1. A slot in seLe4n's queue for the kernel phases | seLe4n | Registered there as WS-VZ (`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`), last in the queue; no row has landed | seLe4n | VM5 |
| X2. A root task that starts separately built programs | seLe4n | Absent; seLe4n's SM10 owns it | seLe4n | VM10.8 |
| X3. SMP closure, for guests on more than one core | seLe4n | In flight (WS-SM) | seLe4n | VM14 |
| X4. The RP1 model | rpi5_machine | Not done (its M5) | rpi5_machine | VM17.5 to VM17.8 under emulation |
| X5. A Raspberry Pi 5 with a serial console | hardware | To be provided | Adam Hall | VM4.7, VM4.9, VM21 |
| X6. seLe4n's Rust Lean runtime as a crate a user program links | seLe4n | Planned there as VZ1.1; still a module of the HAL crate | seLe4n | VM2.3, for any core whose compiled code calls the runtime |

## Debt register

| Item | Where | Why deferred | Owner | Closure target |
|---|---|---|---|---|
| Kernel virtualization support | seLe4n | At the pinned commit seLe4n boots from EL2 into EL1 and installs nothing at EL2, so there are no vCPU or stage-2 objects for Odo to hold.  Odo's design (`docs/spec/ODO_SPEC.md` §1) requires the kernel to own EL2 and expose vCPU, stage-2 and virtual-interrupt capabilities. | seLe4n + WS-VM | The WS-VM phase that brings up the first guest; tracked in seLe4n as well |
| Runtime fault reporting | `rust/odo-rt/src/lib.rs` (panic handler) | The handler parks the thread; reporting the fault to the monitor's supervisor needs the supervisor's endpoint in the boot contract. | WS-VM | With the system manifest (`odo-manifest`) |
| VMM entry and boot contract | `rust/odo-rt/src/lib.rs` (`_start`) | `_start` assumes seLe4n starts the thread with a valid stack and calls the binary's main; the initial register, IPC-buffer and capability layout is not yet specified, and the image has no linker script. | WS-VM | With the root-task / init component (`odo-init`) |
| Guest layout from the manifest | `rust/odo-vmm/src/main.rs` (`GUEST_RAM`) | The guest RAM layout is a constant until the system manifest exists. | WS-VM | With `odo-manifest` |
| Guest memory core predates D2 | `rust/odo-core-guestmem`, `Odo/Extracted/` | D2 has cores written in Lean (`Odo/Core/`); this one is Rust with a hand-written model.  VM2.8 confirms or changes D2 by measurement, so converting it, and the rules in `CLAUDE.md` that describe its form, waits for that. | WS-VM | VM2.8 |
| Error codes across languages | `odo_types::OdoError::code`, `Odo.OdoError.code` | The two tables agree by review; no fixture runs both. | WS-VM | VM2.5 (the differential harness) |
| Side channels between guests | `docs/THREAT_MODEL.md` | Decided (D14) and unbuilt: predictor hardening is a kernel row, and cache timing between domains stays a documented channel. | seLe4n + WS-VM | VM9.9 |
| Branch protection (BTI, PAC) | `rust/rust-toolchain.toml` | `-Zbranch-protection` is unstable on the pinned stable toolchain. | WS-VM | When stabilized, or a target spec carries it |
| Extraction is by hand | `Odo/Extracted/` | Extracted models are written to follow the Rust code and checked by shared fixtures; there is no mechanical Rust-to-Lean extraction. | WS-VM | Revisit when a dependency-free extraction path exists |
