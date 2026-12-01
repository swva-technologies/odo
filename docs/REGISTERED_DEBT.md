# Registered debt

The single home for Odo's workstream index and every deferred item.  A
source comment that defers work cites a row here by its title.

## Workstream index

| ID | Title | Status | Plan |
|---|---|---|---|
| WS-VM | The Odo VMM | VM1 (foundations) in progress at v0.1.0 | `docs/planning/` (the WS-VM plan) |

## Debt register

| Item | Where | Why deferred | Owner | Closure target |
|---|---|---|---|---|
| Kernel virtualization support | seLe4n | At the pinned commit seLe4n boots from EL2 into EL1 and installs nothing at EL2, so there are no vCPU or stage-2 objects for Odo to hold.  Odo's design (`docs/spec/ODO_SPEC.md` §1) requires the kernel to own EL2 and expose vCPU, stage-2 and virtual-interrupt capabilities. | seLe4n + WS-VM | The WS-VM phase that brings up the first guest; tracked in seLe4n as well |
| Runtime fault reporting | `rust/odo-rt/src/lib.rs` (panic handler) | The handler parks the thread; reporting the fault to the monitor's supervisor needs the supervisor's endpoint in the boot contract. | WS-VM | With the system manifest (`odo-manifest`) |
| VMM entry and boot contract | `rust/odo-rt/src/lib.rs` (`_start`) | `_start` assumes seLe4n starts the thread with a valid stack and calls the binary's main; the initial register, IPC-buffer and capability layout is not yet specified, and the image has no linker script. | WS-VM | With the root-task / init component (`odo-init`) |
| Guest layout from the manifest | `rust/odo-vmm/src/main.rs` (`GUEST_RAM`) | The guest RAM layout is a constant until the system manifest exists. | WS-VM | With `odo-manifest` |
| Branch protection (BTI, PAC) | `rust/rust-toolchain.toml` | `-Zbranch-protection` is unstable on the pinned stable toolchain. | WS-VM | When stabilized, or a target spec carries it |
| Extraction is by hand | `Odo/Extracted/` | Extracted models are written to follow the Rust code and checked by shared fixtures; there is no mechanical Rust-to-Lean extraction. | WS-VM | Revisit when a dependency-free extraction path exists |
