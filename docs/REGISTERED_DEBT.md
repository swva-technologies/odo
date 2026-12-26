# Registered debt

The single home for Odo's workstream index and every deferred item.  A
source comment that defers work cites a row here by its title.

## Workstream index

| ID | Title | Status | Plan |
|---|---|---|---|
| WS-VM | The Odo VMM | VM1, VM2 and VM3 are complete: the first proved core is linked and measured, and the guest architecture is specified.  VM4 (the emulated board) is in progress: VM4.2 to VM4.6 are complete, and VM4.1 on `raspi5b`, as 23 bare-metal tests in rpi5_machine (its PR 8, `2d4161c`); they found no fault in the board, so VM4.8 has only seLe4n's pin to move.  VM4.7 and VM4.9 wait for X5.  VM10 (the runtime) is in progress: VM10.1 to VM10.3 and VM10.5 to VM10.7 have landed (v0.1.9).  VM10.4 and VM10.9 are written and tested on the host; closing them, and VM10.8, waits for X2.  VM11 (the manifest and the initialiser) is in progress: VM11.1 to VM11.3, VM11.9 and VM11.10 have landed (v0.1.11); the rest of it waits for X9, X13 and X14.  Meanwhile the cores of VM12 to VM15 are being written ahead of their phases (the plan's §6): those of VM12.1 to VM12.3, VM12.5 to VM12.9, VM13.1, VM13.2, VM13.4, VM14.3, VM15.1 to VM15.3 and VM15.8 have landed (v0.1.31), and so has VM12.8's loader, which unpacks gzip kernels (v0.1.39); their shells wait for the monitor | [`ODO_VMM_WORKSTREAM_PLAN.md`](planning/ODO_VMM_WORKSTREAM_PLAN.md); decisions in [`DECISIONS.md`](DECISIONS.md) |
| WS-MM | Memory: grants, slot pools and the region heap | MM1 is complete (v0.1.18): the dependency gate accepts Cada's proved cores.  MM2 is in progress: Cada's theorems are pinned (MM2.1, v0.1.20) and grants are specified and proved (MM2.2 to MM2.4, v0.1.21), down to the kernel's untypeds (MM2.6, v0.1.22), with the objects that divided blocks cost (v0.1.38).  MM2.5, the demand of a VM, waits for the kernel's vCPU and stage-2 objects (X1).  MM4 is in progress: the slot pool and the capability slots over it have landed (MM4.1 and MM4.2, v0.1.34), with runs of consecutive slots (v0.1.38); MM4.3 comes with VM15 | [`ODO_MEMORY_PLAN.md`](planning/ODO_MEMORY_PLAN.md) |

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
| X7. The proved block tree, slot pool and region heap | Cada, formerly Topomalloc | Delivered, and pinned at `5e29631` (v0.11.0): the memory plan's Y1 to Y4 and Y7.  Y8 is open: no theorem says that `most_divided` is the specification's `Config.maxNodes` | Cada | MM1.3; Y8 for MM6.3 |
| X8. 2 MiB frames before the first Linux guest | seLe4n | Every frame is 4 KiB and at most 65,536 kernel objects exist, so all guests together stay under 256 MiB (D20) | seLe4n WS-VZ | VM12 |
| X9. Non-interference for the observer's own steps, composed over a trace | seLe4n | Partial: `NonInterferenceTrace` covers only steps the observer cannot see | seLe4n | VM11.11 (D21) |
| X10. More than two mutually isolated security labels | seLe4n | The labels its flow checks and its non-interference theorems use have four values, and only one pair of them has no flow either way | seLe4n | VM11.2, VM11.11, VM20.2 |
| X11. Budgets admitted per core | seLe4n | Met at the pinned commit (v0.37.190): the kernel checks each scheduling context alone and leaves the sum to user level.  Odo's manifest adds them up for each core | seLe4n | VM11.2, VM14.2 |
| X12. Guest debug exceptions left in the guest | seLe4n | Its plan (VZ4.4) sets `MDCR_EL2.TDE` for every guest; D22 needs it clear unless a VM is created as debugged, with the debug registers still trapped | seLe4n WS-VZ | VM7.3, VM12 |
| X13. A call that sets a thread's registers | seLe4n | Absent; planned there as SX74.1.  No program can be started at its entry point without it | seLe4n WS-SX | VM11.4, VM11.7 |
| X14. Labels for a manifest's domains | seLe4n | An object's label comes from its untyped's range of object ids (SX53.1); the ranges are compiled in for two domains, so a manifest cannot name its own | seLe4n | VM11.4, VM11.5 |
| X15. The proved gzip decoder | Lean-gz | Delivered, and pinned at `e53c639` (v0.7.0) | Lean-gz | VM12.8 |
| X16. Cleaning memory to the point of coherency from a program | seLe4n | Absent: `SCTLR_EL1.UCI` is clear, so `DC CVAC` traps in a user program, and the page calls are planned there as SX77.1.  A guest's first reads go past the cache | seLe4n WS-SX | VM12.8's shell, VM12.12, VM18.4 |

## Debt register

| Item | Where | Why deferred | Owner | Closure target |
|---|---|---|---|---|
| Kernel virtualization support | seLe4n | At the pinned commit seLe4n boots from EL2 into EL1 and installs nothing at EL2, so there are no vCPU or stage-2 objects for Odo to hold.  Odo's design (`docs/spec/ODO_SPEC.md` §1) requires the kernel to own EL2 and expose vCPU, stage-2 and virtual-interrupt capabilities. | seLe4n + WS-VM | The WS-VM phase that brings up the first guest; tracked in seLe4n as well |
| The event loop and the trace console on seLe4n | `odo_rt::events`, `odo_rt::trace` | Written against `sele4n-sys` and tested against a stand-in for the kernel.  No component has run on seLe4n, so scheduling-context donation is untested.  A trace reaches only a console of the sender's own security label, because seLe4n drops a message to an endpoint of another; tracing across labels needs shared memory and a signal.  No component yet writes the console's lines to a serial port. | WS-VM | VM10.8, when X2 lands |
| Which devices master the bus | `Odo.Spec.Manifest.Region.use` | D12 is checked against what the manifest says of a device.  A manifest that calls a bus master a plain device is accepted, because nothing in Odo lists the board's devices. | WS-VM | VM17.1, which adds D12's final rule to the validator |
| The component that loads a guest's kernel | `odo-kernel-loader` | `load` is written, proved and replayed, and no component calls it, because none can create a VM yet.  Its caller must give it the hash from the manifest and a work area of 90,624 bytes off the stack, and keep anything else from writing the file while it is loaded or the kernel before the guest starts.  It writes the initial file system and the device tree only after the kernel is accepted.  After a refusal it must not start the VM, and must scrub its memory. | WS-VM | VM12.12 for the first guest, VM18.4 for the measured start and its proof |
| A `&mut [u8]` over guest RAM before the VM first runs | `odo_rt::shared` | `load` takes the region as a slice, and `SharedRegion` never makes a reference, because a running guest may write its RAM at any time.  Before the VM first runs nothing else can, so a slice is sound then.  It needs a new `unsafe` constructor in `odo-rt`, reviewed with the component that calls it, which consumes the right to start the VM or otherwise ends the slice before the start. | WS-VM | With the component above |
| What a virtio device with a restricted pool owes a driver | `Odo.Spec.VirtioTransport`, `Odo.Spec.Board` | Found with lean-boot (D24).  No device offers `VIRTIO_F_ACCESS_PLATFORM`; a queue is checked against all of RAM and not the pool; a reset, or turning one queue off, shows as finished before the backend has let go; and nothing asks for `dma-coherent`.  No backend exists yet, so nothing runs with these faults.  The [guest firmware plan](planning/ODO_GUEST_FIRMWARE_PLAN.md) §3 has the fix for each. | WS-VM | VM15.4 and VM15.5 |
| A guest's RAM may end at 2^40 | `Odo.Spec.Board.Guest.Valid` | D6 gives a guest's addresses 39 bits.  No board that Odo runs on has that much RAM. | WS-VM | VM12.9's shell, before the first guest |
| Debian 13 and Fedora 45 do not use the restricted pool | [guest firmware plan](planning/ODO_GUEST_FIRMWARE_PLAN.md) §4 | Their kernels are built without `CONFIG_DMA_RESTRICTED_POOL`.  Limiting their devices to a window of 68 to 70 MiB works with the unmodified images on QEMU, and is recommended (§4.1).  The choice is the owner's, and open. | Adam Hall | VM16.15 |
| The source of a guest's command line | `Odo.Spec.Manifest` | The device tree carries a kernel command line, but the manifest has no field for one and a bundle no item. | WS-VM | VM12.12, whose guests are the first to need one |
| Capability types inside seLe4n's wrappers | `sele4n-sys` | Its calls take a bare `CPtr`, and it has no type for a capability to a reply object, so `odo_rt::events` checks rights and types the reply object itself.  The kernel checks every capability, so this finds mistakes earlier and closes no hole. | seLe4n | When `sele4n-sys` takes `Cap` in its calls |
| A new number for each start of a component | `odo_pool::Life` | A ticket from before a restart is refused because each start of a component has its own number.  The component remembers nothing, so whoever starts it must supply the number, and nothing in Odo starts one yet. | WS-VM | VM18.7, whose manager restarts components |
| The host extensions on QEMU's `virt` board | rpi5_machine `tests/guest` | VM4.1 asks for its test on `virt` too.  The suite is linked for the Raspberry Pi 5's memory map and does not start there; both boards use QEMU's one model of the CPU. | WS-VM | VM5.8, the first kernel row checked on both boards |
| `MDCR_EL2.HPMN` in the kernel's trap configuration | seLe4n's VZ4.4 | Its plan sets 0, which is CONSTRAINED UNPREDICTABLE on the Cortex-A76.  `TPM` traps the counters from a guest either way, so this opens no hole. | seLe4n WS-VZ | VM7.3 |
| Side channels between guests | `docs/THREAT_MODEL.md` | Decided (D14) and unbuilt: predictor hardening is a kernel row, and cache timing between domains stays a documented channel. | seLe4n + WS-VM | VM9.9 |
| Branch protection (BTI, PAC) | `rust/rust-toolchain.toml` | `-Zbranch-protection` is unstable on the pinned stable toolchain. | WS-VM | When stabilized, or a target spec carries it |
