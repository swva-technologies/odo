# Registered debt

The single home for Odo's workstream index and every deferred item.  A
source comment that defers work cites a row here by its title.

## Workstream index

| ID | Title | Status | Plan |
|---|---|---|---|
| WS-VM | The Odo VMM | VM1, VM2 and VM3 are complete: the first proved core is linked and measured, and the guest architecture is specified.  VM10 (the runtime) is in progress: VM10.1 to VM10.3 and VM10.5 to VM10.7 have landed (v0.1.9).  VM10.4 and VM10.9 are written and tested on the host; closing them, and VM10.8, waits for X2.  VM11 (the manifest and the initialiser) is in progress: VM11.1 to VM11.3, VM11.9 and VM11.10 have landed (v0.1.11); the rest of it waits for X9, X13 and X14.  Meanwhile the cores of VM12 to VM15 are being written ahead of their phases (the plan's §6): those of VM12.1 to VM12.3, VM12.5 to VM12.9, VM13.1, VM13.2, VM13.4, VM14.3, VM15.1 to VM15.3 and VM15.8 have landed (v0.1.31), and their shells wait for the monitor | [`ODO_VMM_WORKSTREAM_PLAN.md`](planning/ODO_VMM_WORKSTREAM_PLAN.md); decisions in [`DECISIONS.md`](DECISIONS.md) |
| WS-MM | Memory: grants, slot pools and the region heap | MM1 is complete (v0.1.18): the dependency gate accepts Cada's proved cores.  MM2 is in progress: Cada's theorems are pinned (MM2.1, v0.1.20) and grants are specified and proved (MM2.2 to MM2.4, v0.1.21), down to the kernel's untypeds (MM2.6, v0.1.22).  MM2.5, the demand of a VM, waits for the kernel's vCPU and stage-2 objects (X1) | [`ODO_MEMORY_PLAN.md`](planning/ODO_MEMORY_PLAN.md) |

## Needs from outside Odo

The plan's §7, with where each one stands.

| Item | Where | State | Owner | Needed by |
|---|---|---|---|---|
| X1. A slot in seLe4n's queue for the kernel phases | seLe4n | Registered there as WS-VZ (`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`), last in the queue; no row has landed | seLe4n | VM5 |
| X2. A root task that starts separately built programs | seLe4n | Absent; seLe4n's SM10 owns it | seLe4n | VM10.4, VM10.8, VM10.9 |
| X3. SMP closure, for guests on more than one core | seLe4n | In flight (WS-SM) | seLe4n | VM14 |
| X4. The RP1 model | rpi5_machine | Not done (its M5) | rpi5_machine | VM17.5 to VM17.8 under emulation |
| X5. A Raspberry Pi 5 with a serial console | hardware | To be provided | Adam Hall | VM4.7, VM4.9, VM21 |
| X6. seLe4n's Rust Lean runtime as a crate a user program links | seLe4n | Planned there as VZ1.1; still a module of the HAL crate | seLe4n | the first core whose compiled code calls the runtime; a core on machine words needs none of it (VM2.3) |
| X7. The proved block tree, slot pool and region heap | Cada, formerly Topomalloc | Delivered, and pinned at `9b0eec2` (v0.8.0): the memory plan's Y1 to Y4 and Y7 | Cada | MM1.3 |
| X8. 2 MiB frames before the first Linux guest | seLe4n | Every frame is 4 KiB and at most 65,536 kernel objects exist, so all guests together stay under 256 MiB (D20) | seLe4n WS-VZ | VM12 |
| X9. Non-interference for the observer's own steps, composed over a trace | seLe4n | Partial: `NonInterferenceTrace` covers only steps the observer cannot see | seLe4n | VM11.11 (D21) |
| X10. More than two mutually isolated security labels | seLe4n | The labels its flow checks and its non-interference theorems use have four values, and only one pair of them has no flow either way | seLe4n | VM11.2, VM11.11, VM20.2 |
| X11. Budgets admitted per core | seLe4n | Registered there (WS-CB, CB5.2): the budgets of every scheduling context together may not exceed one core | seLe4n | VM11.2, VM14.2 |
| X12. Guest debug exceptions left in the guest | seLe4n | Its plan (VZ4.4) sets `MDCR_EL2.TDE` for every guest; D22 needs it clear unless a VM is created as debugged, with the debug registers still trapped | seLe4n WS-VZ | VM7.3, VM12 |
| X13. A call that sets a thread's registers | seLe4n | Absent; planned there as SX74.1.  No program can be started at its entry point without it | seLe4n WS-SX | VM11.4, VM11.7 |
| X14. Labels for a manifest's domains | seLe4n | An object's label comes from its untyped's range of object ids (SX53.1); the ranges are compiled in for two domains, so a manifest cannot name its own | seLe4n | VM11.4, VM11.5 |

## Debt register

| Item | Where | Why deferred | Owner | Closure target |
|---|---|---|---|---|
| Kernel virtualization support | seLe4n | At the pinned commit seLe4n boots from EL2 into EL1 and installs nothing at EL2, so there are no vCPU or stage-2 objects for Odo to hold.  Odo's design (`docs/spec/ODO_SPEC.md` §1) requires the kernel to own EL2 and expose vCPU, stage-2 and virtual-interrupt capabilities. | seLe4n + WS-VM | The WS-VM phase that brings up the first guest; tracked in seLe4n as well |
| The event loop and the trace console on seLe4n | `odo_rt::events`, `odo_rt::trace` | Written against `sele4n-sys` and tested against a stand-in for the kernel.  No component has run on seLe4n, so scheduling-context donation is untested.  A trace reaches only a console of the sender's own security label, because seLe4n drops a message to an endpoint of another; tracing across labels needs shared memory and a signal.  No component yet writes the console's lines to a serial port. | WS-VM | VM10.8, when X2 lands |
| Which devices master the bus | `Odo.Spec.Manifest.Region.use` | D12 is checked against what the manifest says of a device.  A manifest that calls a bus master a plain device is accepted, because nothing in Odo lists the board's devices. | WS-VM | VM17.1, which adds D12's final rule to the validator |
| The source of a guest's command line | `Odo.Spec.Manifest` | The device tree carries a kernel command line, but the manifest has no field for one and a bundle no item. | WS-VM | VM12.12, whose guests are the first to need one |
| Capability types inside seLe4n's wrappers | `sele4n-sys` | Its calls take a bare `CPtr`, and it has no type for a capability to a reply object, so `odo_rt::events` checks rights and types the reply object itself.  The kernel checks every capability, so this finds mistakes earlier and closes no hole. | seLe4n | When `sele4n-sys` takes `Cap` in its calls |
| Side channels between guests | `docs/THREAT_MODEL.md` | Decided (D14) and unbuilt: predictor hardening is a kernel row, and cache timing between domains stays a documented channel. | seLe4n + WS-VM | VM9.9 |
| The move to Lean 4.37.1 | `lean-toolchain` | Odo builds with the version that seLe4n and Cada use, and both pinned commits use 4.28.0.  Tried on 4.37.1 with `backward.isDefEq.respectTransparency` and `linter.deprecated` off: the library `Odo` builds, with Cada under the same two options, and Odo's linked cores replay every vector on the host and on the target, at no more than 5 instructions a call above today's costs.  `Odo.System`, which needs seLe4n, and Cada's own linked cores were not tried.  The move sets the version and its hashes in `scripts/setup_env.sh`, both pins, the names Lean deprecated (`if_pos` and its like), and the measured costs that the documents state. | WS-VM | When a commit of seLe4n and one of Cada to pin both use it; the first option goes later, with the proofs that need it |
| Branch protection (BTI, PAC) | `rust/rust-toolchain.toml` | `-Zbranch-protection` is unstable on the pinned stable toolchain. | WS-VM | When stabilized, or a target spec carries it |
