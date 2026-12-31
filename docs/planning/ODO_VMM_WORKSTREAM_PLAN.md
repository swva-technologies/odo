# WS-VM — The Odo virtual machine monitor

> **Workstream**: WS-VM (a verified virtual machine monitor on the seLe4n
> microkernel).
> **Status**: **IN PROGRESS**; the live status of each phase is the workstream
> index in `docs/REGISTERED_DEBT.md`.
> **Baseline**: seLe4n `v0.37.75` (`e7aa16e`), rpi5_machine at `7128b02`, and an
> empty Odo repository. Every statement about those trees was read against
> those commits.
> **Homes**: three repositories. Each phase names the one it lands in:
> `seLe4n` (the kernel's hypervisor support), `Odo` (the monitor, its
> components and their proofs) and `rpi5_machine` (the emulated board the
> gates run on).
> **Rows**: phases VM1–VM21, numbered in the order they are implemented. A row
> consumes only lower-numbered rows. A row that makes a transition live either
> carries the proofs that cover it or names the lower row that does. Rows run
> in sequence unless §6 names them as parallel.
> **Decisions**: D1–D35 (§4), **all decided by the owner**: D1–D17 on
> 2026-11-30, D18–D20 (memory) on 2026-12-23, D21 (one isolation theorem) and
> D22 (guest debug exceptions) on 2026-12-24, D23 (Lean-gz) on 2026-12-25, D24 (lean-boot),
> D25 (a manager's restart), D26 (the MIT license), D27 (a window for devices), D28 (a
> desktop), D29 (native USB and Ethernet drivers on a desktop machine), D30 (the drivers'
> own repository) and D31 (a test bench) on 2026-12-26, D32 (NVMe disks) on 2026-12-28, and D34 (USB disks) and D35 (the
> debug port) on 2026-12-29. D33 (where SHA-256 lives) is in `docs/DECISIONS.md`.
> D3 and D11 were decided against the plan's first default, and the rows were
> reworked to match.
> **Axioms and `sorry`**: none, in either repository. Hardware behaviour the
> proofs rest on is a field of a boundary contract (a hypothesis with a name),
> never a Lean `axiom`.

## 1. What is being built, and the shape of the answer

Odo runs unmodified arm64 guests (Linux first) on seLe4n, on the Raspberry
Pi 5. The goals, in the order they win when they conflict:

1. **Secure.** A guest, and the monitor that serves it, can reach nothing the
   system description did not give them. This is a theorem, not a test result.
2. **Fast.** A guest's common exits never leave the kernel, and its I/O
   crosses one protection boundary, on a path that copies as little as the
   chosen trust level allows.
3. **Feature complete.** §2 lists the features a release must have.

One constraint sits beside the goals and is never traded: **the project has
no dependency it can do without** (D17). Nothing third-party is linked into
any Odo binary. The build needs only the tools seLe4n already needs.

The design rests on five choices. Each is argued where its decision is
recorded (§4), and summarised here.

- **The kernel grows a small hypervisor surface; the monitor stays in user
  space.** seLe4n today has no virtualisation at all (§3, F1). The kernel
  gains exactly what only the kernel can do: second-stage address spaces,
  a VCPU object, the world switch, the virtual interrupt interface and the
  delivery of guest exits. Everything a guest can talk to at length (device
  models, the interrupt distributor, the firmware interface) is user-level
  code with no more authority than its capabilities.
- **The kernel runs at EL2 with the Virtualization Host Extensions (D1).**
  Native threads keep their one-stage translation and every existing proof
  about it. Only guests pay for a second stage.
- **One monitor per virtual machine, and device backends in their own
  protection domains.** A monitor is in its guest's trust domain: compromising
  it yields that guest and nothing else. A backend serves several guests and
  is trusted by each only for what that guest sends it.
- **Every decision on guest-controlled input is made by proved code (D2).**
  The decision logic of the monitor and the backends lives in small cores
  with Lean theorems over them. Rust carries everything else: the runtime,
  the drivers, the memory and register access, the run loops. Rust's type
  system keeps the two apart: guest-controlled data has a type a shell cannot
  branch on (§5.3).
- **The system is built from a description that is checked before it runs.**
  A manifest names every virtual machine, component, memory region, interrupt
  and channel. A proved validator accepts it, a small initialiser distributes
  capabilities from it, and a Lean theorem says the resulting distribution
  confines every subject to its row of the manifest.

## 2. What "feature complete" means

A release has every item in this list. Each names the phase that delivers it.
Items marked *(stretch)* are planned rows but do not gate the first release.

| Area | Feature | Phase |
|------|---------|-------|
| Guests | Unmodified arm64 Linux (Raspberry Pi OS kernel and mainline), booted from `Image`, initramfs and a generated device tree | VM12 |
| Guests | seLe4n itself as a guest (its `virt` image already boots at EL1), and the rpi5_machine bare-metal suite as conformance guests | VM12 |
| Processors | 1 to 4 virtual processors, PSCI 1.1 `CPU_ON`/`CPU_OFF`/`CPU_SUSPEND`/`SYSTEM_OFF`/`SYSTEM_RESET`, SMCCC 1.1 discovery | VM12, VM14 |
| Processors | Per-VCPU scheduling contexts (budget and period), pinning to a core, priorities | VM14 |
| Memory | Static guest RAM, 4 KiB pages and 2 MiB / 1 GiB blocks, no overcommit | VM6, VM19 |
| Memory | Declared shared regions between named parties; free-page reporting *(stretch)* | VM15, VM18 |
| Interrupts | A GICv2 virtual interrupt controller: SGIs, PPIs, SPIs, level and edge, priorities, hardware-linked interrupts for passthrough | VM8, VM13, VM17 |
| Time | Virtual timer run directly; physical timer emulated; per-VM counter offset; stolen-time reporting *(stretch)* | VM8, VM13 |
| Devices | virtio-mmio (modern): console, block, network, entropy, socket (`vsock`) | VM15, VM16 |
| Devices | Real-time clock and watchdog | VM16 |
| Devices | Three kinds of disk behind the block service: an SD card, an NVMe disk on the external connector, confined by its bridge (D32), and USB disks (D34) | VM16, VM17 |
| Desktop | One screen shared by several VMs, each in windows whose frame Odo draws; keyboard and mouse input that reaches only the VM in focus; stock Linux drivers (`virtio-gpu` without 3D, `virtio-input`) in the guest (D28) | VM16, VM17 |
| Devices | Passthrough of a platform device (its registers and interrupts) to one guest, with DMA confined (D12) | VM17 |
| Lifecycle | Create, start, pause, resume, reset, shut down, destroy with revocation and scrubbing; restart policy on a crash | VM18 |
| Integrity | Guest images measured against the manifest before they run; the manifest covered by the board's signed boot | VM11, VM18 |
| Operation | Per-VM console multiplexing, exit and I/O counters, a trace buffer; a debugger stub in development builds *(stretch)* | VM16, VM19 |
| Platforms | Raspberry Pi 5 hardware, rpi5_machine's `raspi5b`, QEMU `virt` | VM5, VM21 |

Deliberately absent, with the reason:

- **Nested virtualisation.** The Cortex-A76 has no `FEAT_NV`.
- **Memory overcommit, swapping, live migration.** Each trades the isolation
  or timing guarantees this project exists for. Snapshots are not planned.
- **3D graphics, video decoding, sound, touch and a clipboard shared between
  VMs.** The first two need the graphics processor, and its IOMMU lets any address outside one
  fixed range through to memory. A shared clipboard is a channel between VMs and needs a decision of its own.
- **Emulated legacy hardware** (IDE, e1000, VGA). Every emulated device is
  attack surface in the monitor. Guests get virtio or a real device.
- **Guests other than AArch64 at EL1.** AArch32 guests are refused
  (`HCR_EL2.RW` is fixed at 1).

## 3. Facts the rows rest on

Each fact is stated once here and cited by its letter.

- **F1. seLe4n leaves EL2 at boot and has no hypervisor object.** The Pi 5's
  firmware enters the kernel at EL2. `rust/sele4n-hal/src/boot.S`
  (`.L_enter_el1`, `:462-528`) writes `HCR_EL2 := RW` alone and returns to
  EL1. `SeLe4n/Kernel/Architecture/ExceptionModel.lean:190` models EL0 and
  EL1 only, and `exceptionLevelFromSpsr` collapses EL2 into EL1
  (`InterruptDispatch.lean:442`). `KernelObject`
  (`SeLe4n/Model/Object/Structures.lean:3826`) has ten kinds, none a VCPU.
  The seL4 conformance table records VCPU capabilities as a type seLe4n does
  not have (`SeLe4n/Testing/Sel4ConformanceTable.lean:128`).
- **F2. seLe4n follows seL4-MCS's ABI.** Eleven syscalls, invocation labels
  numbered as seL4's generator numbers them for aarch64 with MCS and SMP and
  **without** the hypervisor option (`SyscallId.label?`,
  `SeLe4n/Model/Object/Types.lean:5527`); seLe4n's own operations take labels
  57 and up. Fault tags are the MCS layout, with 7, 8 and 9 reserved by seL4
  for `VGICMaintenance`, `VCPUFault` and `VPPIEvent`
  (`SeLe4n/Kernel/Architecture/Fault.lean:344`).
- **F3. The kernel's standing rules bind the new kernel code.** A kernel
  entry allocates nothing; every transition is a deterministic executable
  function; each subsystem splits Operations from Invariant; every invariant
  joins `proofLayerInvariantBundle`; every step has a non-interference
  theorem; gates read code, not prose (seLe4n `CLAUDE.md`).
- **F4. The board.** Four Cortex-A76 cores (ARMv8.2-A: VHE, 16-bit VMIDs,
  40-bit physical addresses; no nested virtualisation, no fine-grained
  traps, no MPAM). A GIC-400: GICv2 with the virtualisation extensions,
  maintenance interrupt on PPI 9 (INTID 25), EL2 physical timer on INTID 26,
  EL1 virtual timer on INTID 27; the EL2 virtual timer is not connected
  (rpi5_machine `docs/hardware/bcm2712.md`). The number of list registers is
  read from `GICH_VTR` at boot; a GIC-400 has four.
- **F5. There is no SMMU in front of PCIe or RP1.** The downstream device
  tree has Broadcom IOMMUs for some SoC blocks, and none for the PCIe root
  complexes. RP1 (Ethernet, USB, the 40-pin header) is a PCIe endpoint that
  masters the bus. Each root complex translates inbound PCI addresses to DRAM
  through programmable windows (rpi5_machine `bcm2712.md`, *PCIe windows*).
  **Unverified on hardware**: that an inbound window narrower than all of
  DRAM is honoured for every RP1 master. VM4.9 decides it. The external connector
  has a root complex of its own with ten such windows. odo-drive proves that they
  can confine a disk there without an SMMU, if the bridge does what its registers
  say (X20, its assumption A10). On a board whose devices sit behind an Arm SMMUv3, that can do the same
  (its assumption A11). Both worked in odo-drive's tests on emulated machines; only a real board can confirm either.
- **F6. The kernel's user side is thin today.** `sele4n-sys` wraps the
  syscalls with phantom-typed capability handles and no `unsafe`. There is no
  user-level runtime, loader or root task beyond the boot's in-image
  exercisers; seLe4n's register carries the missing user program as SM10's
  (`docs/REGISTERED_DEBT.md`, section B). Odo needs a root task that loads
  separately built programs (§7, X2).
- **F7. Device memory is already separate.** An untyped can be a device
  untyped (`UntypedObject.isDevice`), a device untyped backs no kernel object,
  and the mapping check refuses an uncached alias of RAM. Passthrough builds
  on this.
- **F8. seLe4n already links Lean into a bare-metal Rust image.** The kernel
  is Lean compiled to C and linked with a Rust implementation of the Lean
  runtime (`rust/sele4n-hal/src/lean_runtime/`). That path is D2's fallback.
- **F9. rpi5_machine models what the kernel phases need.** `raspi5b` enters
  at EL2, has the GIC-400's virtual interface and maintenance PPI, and passes
  a bare-metal suite at EL2. Its RP1 model (its milestone M5) was not done at the baseline
  and is since `0da91e0` (§7, X4). At `1d0ec36` it also models the later D0 silicon,
  saves and restores a running machine, and replays a recorded run on one core.

## 4. Owner decisions

Every decision below is the owner's, and the rows are written against it.
Reopening one changes the rows that cite it.

- **D1. Where the kernel runs.** *Decided by the owner (2026-11-30):* at **EL2 with `HCR_EL2.E2H = 1`**
  (VHE). Native threads run at EL0 in the EL2&0 regime (`TGE = 1`) with the
  one-stage translation, ASIDs and W^X rules they have today; the EL1 system
  register names the HAL already uses are redirected by the architecture, so
  most HAL code is unchanged. Guests run in the EL1&0 regime under a second
  stage. *Alternative:* seL4's shape, the kernel at EL2 without VHE, where
  every native address space becomes a second-stage table. It would restate
  every VSpace proof over the stage-2 descriptor format and make every native
  thread pay for it. *Changes:* VM5, VM6. When the kernel is entered at EL1
  (QEMU `virt` without `virtualization=on`) it runs as today and refuses to
  create hypervisor objects.
- **D2. How the proved cores are built.** Two forms give a machine-checked
  link between the running code and its Lean specification, and VM2 builds
  one core and measures it before any other core is written.
  *Decided by the owner (2026-11-30):* **cores are written in Lean and linked
  into the Rust components**, the way seLe4n builds its kernel: Lean compiled to native
  code, called from Rust across a narrow C ABI, with the Lean runtime seLe4n
  already implements in Rust (F8) and seLe4n's allocation-free discipline
  (a fast in-place form joined to the specification by an `_eq` or `@[csimp]`
  proof). It adds no tool and no trusted translator beyond what the kernel
  under Odo already trusts, which is what D17 asks for.
  *Alternative:* cores are written in safe Rust in the subset **Aeneas** (with
  Charon) translates to Lean, and Lean theorems state that the translation
  refines the specification. The cores stay Rust and inline into their
  callers. The cost is three verification-time tools (a pinned nightly
  compiler for Charon, an OCaml tool, and its Lean support library), none of
  them linked into a binary. It is taken only if VM2's measurements show the
  default cannot meet the performance budgets and the owner accepts the tools.
  *Changes:* the form of the core rows in VM11–VM16; their specifications
  and theorems are the same either way.
- **D3. The kernel's hypervisor interface.** *Decided by the owner
  (2026-11-30):* a **seLe4n-native interface**, designed for this kernel's
  proofs and for speed, and not seL4's ARM hypervisor API. It is designed
  whole, once, in VM5.10, before any operation is modelled: the operations on
  guest spaces and VCPUs, their labels (after seLe4n's current last, so no
  existing label moves, F2), the exit and interrupt fault tags, and every
  message layout. D7 and D8 are part of it. The seL4 conformance table
  records these operations as seLe4n's own, as it does the service registry,
  and seL4's hypervisor labels stay absent. seL4's API remains the reference
  the design is compared against, so that each difference is a stated choice.
- **D4. The guest address space object.** *Decided by the owner (2026-11-30):* a **new object kind**,
  the guest space, beside `vspaceRoot`, sharing the page-table object and the
  table-walk code but with its own descriptor encoding, its own identifier
  space (VMIDs) and its own invariants. A flag on `vspaceRoot` would put a
  case split in every existing VSpace proof.
- **D5. W^X and guest memory.** A guest manages its own first stage, so its
  second stage must be able to map RAM read-write-execute. *Decided by the
  owner (2026-11-30):* the per-frame W^X invariant stays as it is for native mappings; a frame mapped
  in a guest space is **guest memory**, and the new invariant is that guest
  memory is never executable in a native address space and never mapped in two
  guest spaces unless a shared-region capability says so.
- **D6. Guest physical address width.** *Decided by the owner (2026-11-30):* **39 bits**, a three-level
  second stage starting at level 1 with one root table. A guest sees at most
  512 GiB, and a second-stage walk is one level shorter than a 40-bit layout
  needs.
- **D7. What the kernel handles without the monitor.** *Decided by the owner
  (2026-11-30):* only what
  is cheap, bounded and needs no policy: saving and restoring the virtual
  timer and delivering its interrupt; blocking a VCPU that executes `WFI`
  until a virtual interrupt is pending; refilling list registers from the
  VCPU's own pending set; lazy FP/SIMD switching. Every other exit goes to
  the monitor.
- **D8. The exit message.** seL4 delivers a syndrome and leaves the monitor to
  read and write registers with further calls. *Decided by the owner (2026-11-30),
  within D3's design:* one fault message
  carries the syndrome, the faulting guest physical address and the value of
  the register the syndrome names; the reply may carry one register value and
  a program-counter advance. An emulated register access is one IPC round
  trip.
- **D9. Threads in a monitor.** *Decided by the owner (2026-11-30):* one handler thread per VCPU, each
  waiting on that VCPU's fault endpoint, so the exit path takes no lock.
  State shared by a VM's VCPUs (the distributor, the device bus) lives in
  proved sequential cores owned by one **passive server thread per VM**,
  called over IPC with scheduling-context donation. Mutual exclusion and
  bounded priority inversion then come from the kernel's own theorems
  (`donationChainAcyclic`, `pip_bounded_inversion`) and not from a lock
  written in the monitor.
- **D10. How much of a guest a backend can see.** *Decided by the owner
  (2026-11-30):* a **restricted
  pool**. The guest's device tree marks virtio devices with a restricted DMA
  pool, the guest bounces I/O buffers through it, and only the pool is mapped
  in the backend. *Opt-in per VM in the manifest:* the backend maps all guest
  RAM (no bounce copy, and the backend joins that guest's trust domain).
- **D11. Kernel shortcuts for I/O.** *Decided by the owner (2026-11-30):*
  **both are built up front**, as part of the kernel's hypervisor surface. A
  **doorbell** (VM8.5): a guest write to a registered address signals a
  notification without waking the monitor. A **virtual interrupt line
  capability** (VM9.8): a backend raises one named guest interrupt, and no
  other, without the monitor. The virtio data path therefore never enters the
  monitor after a device is configured, and VM15 is written against that.
- **D12. Devices that master the bus.** *Decided by the owner (2026-11-30):* no guest is given such a
  device until VM4.9 confirms on hardware that the root complex's inbound
  window confines it. If it does, the device goes to one **driver domain**
  whose RAM is exactly the window. If it does not, such devices are served
  only by native drivers the system trusts for memory integrity, and the
  manifest validator refuses the passthrough.
- **D13. Cryptography.** *Decided by the owner (2026-11-30):* Odo contains **one** cryptographic
  function, SHA-256, as a proved core checked against a Lean specification,
  used to measure guest images against the manifest. Odo contains no
  signature code: the manifest is part of the boot image, and the
  authenticity of the boot image is the board's signed boot. A signature
  check inside Odo would be either a third-party crate or hand-written
  public-key cryptography, and D17 and prudence refuse both.
- **D14. Speculation.** *Decided by the owner (2026-11-30):* the kernel hardens the branch predictor on
  every switch between VCPUs of different domains and offers guests the
  SMCCC workaround calls; the manifest may also dedicate cores to a domain.
  Cache timing between domains that share a core or the L3 stays a documented
  channel, as it is in seLe4n's covert-channel registry.
- **D15. The guest's board.** *Decided by the owner (2026-11-30):* a small fixed **Odo virtual board**
  (RAM, a GICv2, the generic timer, PSCI, virtio-mmio slots, optional
  passthrough windows), described to the guest only by a generated device
  tree. It is not shaped like a Pi 5.
- **D16. Repository rules.** *Decided by the owner (2026-11-30):* Odo adopts seLe4n's contributor rules
  unchanged where they apply (no `sorry`/`axiom`, module build before commit,
  internal-first naming, registered deferrals, gates read code, one patch
  version per PR, numbering is the schedule), stated in Odo's own `CLAUDE.md`.
  The `sorry`/`axiom` rule is enforced by an axiom audit in Lean over every
  `Odo.*` declaration, not by a text search.
- **D17. Dependencies.** *Decided by the owner:* as few as possible, none
  where possible. This plan reads that as four rules.
  1. **Nothing third-party is linked.** The Rust workspace depends only on
     its own crates, on Cada's named cores (D19), on Lean-gz's decoder (D23) and on seLe4n's (`sele4n-types`,
     `sele4n-abi`, `sele4n-sys`), pinned by commit. The Lean project depends only on Lean's
     core and standard library, on the libraries of Cada and Lean-gz and, in `Odo.System` alone, on
     seLe4n. No Mathlib.
  2. **Formats and protocols are written in tree**: ELF, the device tree,
     virtio, the GIC, PSCI, SHA-256, the manifest's encoding. Each is small
     when restricted to what Odo uses, and each is a proved core.
  3. **Tools are seLe4n's tools**: Lean and Lake, the pinned Rust toolchain,
     a C compiler for Lean's output, Python and shell for gates, QEMU through
     rpi5_machine. A new tool needs a decision record. That is why D2's
     default is the form that needs none, and why this plan uses no external
     fuzzing engine, model checker or lint framework. One tool comes from
     PyPI: the Devicetree project's validator, which rpi5_machine uses too and
     which VM12.9 asks for. Each of its files is held to a hash.
  4. **A gate enforces it**, reading `cargo metadata` and Lake's manifest:
     any dependency that is not an in-tree path or the pinned seLe4n commit
     fails the hygiene tier. D19 and D23 each add one named exception.
- **D18. Allocation.** *Decided by the owner (2026-12-23):* memory is owned
  through **grants** made at boot, VM create and VM destroy, and divided by
  fixed-capacity **slot pools**. A component may also hold one **region heap**,
  inside a fixed region of its own, for setup and control work. A guest exit
  and an I/O request allocate nothing, a core allocates nothing (D2), and no
  component has a global allocator. *Alternatives:* no allocator at all, which
  cannot reuse a destroyed VM's memory for another size; one heap over all
  memory, whose owner could reach every guest. *Changes:* the
  [memory plan](ODO_MEMORY_PLAN.md) (WS-MM), VM10, VM11, VM15, VM18.
- **D19. Cada.** *Decided by the owner (2026-12-23), when the project was called
  Topomalloc:* the two proved allocator primitives, and the region heap made of
  them, come from Cada, a first-party project, as kernel-independent crates and
  one Lake library pinned to one commit. They may bring no dependency of their
  own. The general-purpose heap Topomalloc had is never linked; Cada retired it
  in its 0.5.0. This extends D17's first rule by name and leaves the rest of it
  unchanged. *Changes:* the dependency gate (MM1.3).
- **D20. Guest RAM is 2 MiB blocks from the first guest.** *Decided by the
  owner (2026-12-23):* a frame is a kernel object and the kernel holds 65,536
  of them, so 4 KiB frames cannot give all guests together 256 MiB. 2 MiB
  frames move from VM19 to VM6; 1 GiB blocks stay in VM19. *Changes:* VM6.11
  to VM6.13, VM19.2.
- **D21. One isolation theorem, down to the kernel.** *Decided by the owner
  (2026-12-24):* VM isolation (T6) is **one Lean theorem** that runs from the
  manifest to the kernel's own transitions, through the memory each VM is
  given, and applies seLe4n's and Cada's theorems directly. Its states
  are seLe4n's `SystemState`, its steps are seLe4n's steps, and what a VM
  observes is seLe4n's `lowEquivalent`. Odo restates no kernel type and assumes
  no kernel property: whatever T6 needs of the kernel is a seLe4n theorem its
  proof applies, and one that is missing is proved in seLe4n (X9), never taken
  as a hypothesis in Odo. The hypotheses left are the named hardware contracts.
  The allocator is inside the theorem (the owner's second message, same day):
  that two VMs' memory is disjoint is concluded from Cada's theorems
  about the cores that run, and is not assumed. *Alternative:* an abstract
  kernel interface in Odo that seLe4n is separately shown to meet, which leaves
  a second kernel model that can drift from the first. *Changes:* VM11.11,
  VM20.2, and the memory plan's §4.5, MM2.6 and Y7.
- **D22. Guest debug exceptions stay in the guest.** *Decided by the owner
  (2026-12-24):* the kernel leaves `MDCR_EL2.TDE` clear, so a guest kernel's
  `BRK` (Linux's `WARN` and kprobes) goes straight to that kernel, with no exit
  and no monitor code. Debugging a VM from outside is opt-in, per VM, in the
  manifest; only there is `TDE` set. The plan's own choice from
  VM3 stands beside it: the debug registers stay trapped (`TDA`, `TDOSA`,
  `TDRA`) and read zero, so hardware breakpoints, watchpoints and single-step
  are unavailable inside a guest. *Alternative:* seLe4n's plan
  as it stands (VZ4.4), which sets `TDE` for every guest, so each `BRK` exits
  to the monitor and is injected back. *Changes:* VM4.6, VM7.3, VM11.1, VM11.2,
  and X12.
- **D23. Lean-gz.** *Decided by the owner (2026-12-25):* an arm64 kernel usually
  comes as `Image.gz` and cannot unpack itself, so Odo unpacks it. The gzip
  decoder comes from Lean-gz, a first-party project built for Odo: written and
  proved in Lean, compiled to C and linked into Rust, as a kernel-independent
  crate and one Lake library pinned to one commit. Of its crates Odo uses
  `lean-gz` alone, and it may bring no dependency of its own. Odo's
  specifications may import what Lean-gz specifies (the `Spec` files of its units), and only its
  proofs may use Lean-gz's. This extends D17's first rule by name, as D19 does,
  and leaves the rest of it unchanged. *Alternatives:* a decoder written in Odo,
  which would prove the same thing twice; plain `Image` files only. *Changes:* the
  dependency gate, VM12.8, VM18.4.
- **D24. lean-boot.** *Decided by the owner (2026-12-26):* a guest boots a
  distribution's own disk image through lean-boot, a first-party UEFI firmware
  that runs inside the guest. It is guest code: the monitor has no UEFI service and
  no private call for it, and no theorem of Odo's rests on it. Odo loads its image as
  it loads a kernel, pinned by commit and SHA-256, and links none of its code. A fault in it is reported and not
  worked around. *Alternatives:* UEFI services in the monitor, which would put every
  guest's boot in the trusted code; kernels loaded by Odo alone, which an unmodified
  disk image does not offer. *Changes:* VM12.8, VM15.4, VM15.5, VM16.3, VM16.7,
  VM16.11, VM16.14, VM16.15, VM16.16, VM21.1; the
  [guest firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) has the reasons.
- **D25. A manager that restarts.** *Decided by the owner (2026-12-26):* it rebuilds its
  block trees and goes on, and the VMs keep running. It reads the untypeds it still
  holds from the kernel, and trusts no record of its own, because it may have crashed
  from a fault of its own. Cada checks the blocks before it builds the tree
  (`from_all_blocks`). If the check fails, that reserve is revoked and starts fresh. No
  isolation theorem rests on the rebuild. A small supervisor of its own starts the
  manager again, because whatever can restart the manager can control it. *Alternatives:*
  always revoke and start fresh, which proves nothing new but stops every VM; the
  initialiser as supervisor, which would keep all the boot code loaded. *Changes:* MM6.1, MM6.5, VM18.7, X17; the
  [memory plan](ODO_MEMORY_PLAN.md) §4.8 has the steps.
- **D26. Odo's license is MIT.** *Decided by the owner (2026-12-26):* it was
  GPL-3.0-or-later up to version 0.1.41, and those versions stay so. Cada, Lean-gz and
  lean-boot are MIT too, and so are the three seLe4n crates that `odo-rt` links, from
  seLe4n v0.37.200. seLe4n's kernel, its proofs and its other crates stay
  GPL-3.0-or-later. `Odo.System` imports the kernel's model, so what is built from it and
  given to others must meet the GPL's terms as well. The same would hold for a component
  that links seLe4n's Lean runtime (X6).
- **D27. A window for devices.** *Decided by the owner (2026-12-26):* a guest whose
  kernel has no support for restricted pools (Debian 13, Fedora 45) gets a window. Its
  device tree says that virtio devices reach only 36 MiB at the bottom of RAM (70 MiB until 0.1.43), the
  stock kernel copies through its own bounce buffer there, and the backend maps the
  window and nothing else. D10 stands: the pool stays the default, and all of RAM stays
  an opt-in. Linux may put a little ordinary memory into a window, which a pool
  rules out. *Alternatives:* mapping the pages of each request, about ten times the
  instructions of the copy and a monitor on the data path; all of RAM; a rebuilt
  kernel. *Changes:* VM15.4, VM16.15; the
  [guest firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §4 has the measurements.
  Built in v0.3.3, as the devices' *common pool*, and not together with a window on the desktop.

- **D28. A desktop.** *Decided by the owner (2026-12-26):* the first release shows several VMs on one
  screen and shares one keyboard and mouse among them. Every part is a component of its own: a
  display driver, a **screen service** that draws the windows, an **input service** that decides
  who hears a key. Guests use their stock drivers. The
  [desktop plan](ODO_DESKTOP_PLAN.md) has the design, and what is trusted. *Alternatives:* a desktop after the first
  release; devices isolated and no screen. *Changes:*
  VM16.17 to VM16.25, VM17.8 to VM17.11, VM20.1, VM21.1, X18, X19.
- **D29. USB and Ethernet on a machine with a desktop.** *Decided by the owner (2026-12-26):* the board's
  own USB and Ethernet share one PCIe function, and so one window onto memory. A guest that held either could
  reach the other's buffers, the user's typing among them. So on a machine with a desktop no guest holds
  any device behind that function, whatever VM4.9 finds: native drivers run them, and a proved core
  computes each address they give a device. D12 stands for every other machine and for a card on the
  external connector. *Alternatives:* one Linux driver VM for both, which could read and fake the typing;
  a native USB driver with the network on a card. *Changes:* VM17.1, VM17.6 to VM17.10; the desktop plan's §4.

- **D30. The drivers have a repository of their own.** *Decided by the owner (2026-12-26):* the USB,
  Ethernet and SD card drivers are a first-party project, odo-drive (`swva-technologies/odo-drive`), as Cada and Lean-gz are: proved cores in Lean and a thin Rust
  part, as libraries that know neither Odo nor seLe4n. They are written for kinds of controller (SDHCI, xHCI,
  the Cadence GEM family; later also NVMe, PL011 serial ports and the RNG200 random number generator) and not for a board: what is special to one board is a small part beside them, which gives a device
  no address. The proofs hold for every accepted configuration. Odo pins one reviewed commit and names each crate
  it uses, which extends D17's first rule by name as D19 and D23 do. They owe Odo one theorem above
  all: every address and length given to a device lies in the memory set aside for it. Odo keeps the programs
  around them, the policy (who hears a key, who reaches a sector or a port) and the virtual devices.
  *Alternatives:* a repository for USB alone; all three in Odo; drivers for the Raspberry Pi 5 alone. *Changes:* the dependency gate and `CLAUDE.md`,
  when VM16.5 adds the pin; VM16.1, VM16.4, VM16.5, VM17.4, VM17.7 to VM17.9; X20.
- **D31. A test bench before the kernel is ready.** *Decided by the owner (2026-12-26):* Odo's monitor is
  built and run now, against a stand-in for the kernel, so that mistakes in how the proved cores fit together show before seLe4n can run a
  guest. The stand-in, `odo-bench`, is a bare-metal test program at EL2 on QEMU's `virt` machine, for one guest or two.
  `unsafe` may live in it. It is part of no release, isolates nothing, and no claim rests on it: a row whose check is a guest under
  the kernel still closes there. The monitor makes no kernel call itself. What it needs is a trait, which the bench implements now and
  seLe4n's calls later. The bench also boots Ubuntu 24.04's own kernel, pinned by its hash and loaded as a file,
  and that Linux loads the distribution's own drivers of a screen, a keyboard and a pointer. Two of them run side by side, each in a window, with a network between them.
  It boots Ubuntu 24.04, Debian 13 and Fedora 45 from the distributions' own disk images too, through lean-boot (D24), and a test logs in to them.
  *Alternatives:* the device cores first; small fixes only. *Changes:* `CLAUDE.md`, the unsafe census, VM12.
- **D32. NVMe disks.** *Decided by the owner (2026-12-28):* the first release serves an NVMe disk on the external connector
  as well as the SD card, and waits for a test on a real board that the connector's bridge confines the disk (VM4.9). A disk is a
  bus master of its own, so Odo connects none without the bridge's windows or, on a board that has one, an SMMU (VM17.14). If the board does not honour them, the question goes back
  to the owner. *Alternatives:* a stretch row that does not gate the release; SD cards only. *Changes:* VM4.9, VM17.12, VM21.1, X20.
- **D34. USB disks.** *Decided by the owner (2026-12-29):* the first release serves USB disks as well, and waits for them
  and their test on a real board. Such a disk reaches no memory by itself, so it is the one for whoever does not trust the disk.
  *Alternatives:* added when ready, without holding up the release. *Changes:* VM17.13, VM21.1, X20.
- **D35. The debug port.** *Decided by the owner (2026-12-29):* in a release build Odo's console owns the Raspberry Pi 5's debug
  port for good. seLe4n may print there while it boots, and stops for good before the port is given to Odo, so a later
  error of the kernel is not shown there. A debug build is an option: there seLe4n keeps the port, and Odo's console uses another
  PL011, such as one on the 40-pin header. Either way each port has one owner, as odo-drive's duty C18 asks.
  *Alternatives:* the kernel keeps the port in every build. *Changes:* VM10.9, VM16.1, X21.

## 5. Architecture

### 5.1 Subjects and what each is trusted for

```
 EL0  ┌────────────┐ ┌────────────┐   ┌───────────┐ ┌───────────┐ ┌──────────┐
      │ monitor A  │ │ monitor B  │   │ block     │ │ network   │ │ console  │
      │ (VM A only)│ │ (VM B only)│   │ backend   │ │ backend   │ │ mux      │
      └─────┬──────┘ └─────┬──────┘   └────┬──────┘ └────┬──────┘ └────┬─────┘
            │ exits        │               │ rings + notifications     │
      ┌─────┴──────┐ ┌─────┴──────┐   ┌────┴──────┐ ┌────┴──────┐ ┌────┴─────┐
 EL1  │  guest A   │ │  guest B   │   │ SD driver │ │ Ethernet  │ │ UART     │
 /EL0 │ (stage 2)  │ │ (stage 2)  │   │           │ │ driver    │ │ driver   │
      └────────────┘ └────────────┘   └───────────┘ └───────────┘ └──────────┘
      ┌──────────────────────────────────────────────────────────────────────┐
 EL0  │ initialiser (runs once) · VM manager (lifecycle) · its supervisor    │
      └──────────────────────────────────────────────────────────────────────┘
 EL2  ┌──────────────────────────────────────────────────────────────────────┐
      │ seLe4n: capabilities, IPC, scheduling contexts, native address       │
      │ spaces, and (new) guest spaces, VCPUs, virtual interrupt interface   │
      └──────────────────────────────────────────────────────────────────────┘
```

| Subject | Holds | Trusted by | Trusted for |
|---------|-------|------------|-------------|
| seLe4n | everything | all | everything; its proofs are the base of every claim |
| Initialiser | all initial capabilities, until it exits | all | distributing them as the validated manifest says, then dropping its own |
| VM manager | lifecycle authority over the VMs the manifest lets it manage | those VMs | availability only: it can stop and restart a VM, and cannot read its memory |
| Supervisor | control of the manager's thread and writable memory, and a copy of that memory as it was at the start | the VMs the manager serves | what the manager is trusted for: whatever can restart the manager can control it |
| Monitor of VM *v* | *v*'s VCPUs, guest space, fault endpoints, device channels | guest *v* only | *v*'s correct execution. A compromised monitor is a compromised *v* |
| Backend | its device driver's channel and one channel per client VM | its clients | the data they send it (D10), and availability of the device |
| Driver | one device's registers and interrupts | its backend | the device's data. A driver of a bus-mastering device: see D12 |
| Guest | nothing but its second stage | nobody | nothing |

### 5.2 The claims, as theorems

These are the statements the plan exists to prove. Each names the phase that
closes it. All are zero-`sorry`, zero-`axiom`.

- **T1. Kernel invariants (seLe4n).** The hypervisor objects' invariants
  (VMID uniqueness, guest-space well-formedness, guest memory exclusivity
  under D5, VCPU and thread binding symmetry, list-register well-formedness,
  fixed trap configuration) are conjuncts of `proofLayerInvariantBundle` and
  are preserved by every kernel step. *VM6–VM9.*
- **T2. Kernel non-interference (seLe4n).** Every new step has a
  non-interference theorem, and a **guest step** (the guest running between
  two exits) is a step of the model confined, under the platform's stage-2
  contract, to the guest's own mapped memory and its own VCPU. *VM9.*
- **T3. Core refinement (Odo).** Each proved core refines its Lean
  specification, is total on every input, and performs every guest-memory
  access inside the regions it was given. *VM11–VM16, one theorem per core.*
- **T4. Bounded work (Odo).** Each core's step count is bounded by a function
  of configuration alone, never of guest-supplied data: a guest cannot make a
  monitor or a backend loop. *With T3.*
- **T5. Authority confinement (Odo over seLe4n).** For every manifest the
  validator accepts, the capability distribution the initialiser produces
  gives each subject no authority outside its row, and no sequence of kernel
  operations by any subjects enlarges it beyond the manifest's declared
  channels. *VM11.*
- **T6. VM isolation (Odo over seLe4n).** For two VMs in domains with no
  declared flow, the observations of one are independent of the other's
  behaviour. One theorem over seLe4n's own state, steps and observation (D21),
  its proof applying seLe4n's trace non-interference theorem (T2), Cada's
  allocator theorems (the memory plan's §4.5), T5 and the backends' refinement
  theorems (T3). Its only hypotheses are a manifest the validator accepts and
  the named hardware contracts. What loading a guest's kernel contributes is
  `Odo.Refinement.KernelLoad.confined`: whatever the file holds, the loader
  changes only that VM's region of RAM and its own work area. *Its native form
  VM11, whole VM20.*
- **T7. Temporal isolation (Odo over seLe4n).** Each VCPU receives its
  configured budget in every period regardless of what other VMs do,
  inherited from seLe4n's `refill_window_bound`. *VM20.*
- **T8. Measured start (Odo).** A VM's first instruction runs only after the
  hash of every image loaded into it equals the manifest's. The hash is of the
  image's *file*. Where the file is a gzip kernel (D23), guest memory holds what
  the measured file unpacks to, by a proved decoder, and not the measured bytes.
  So the theorem has two obligations of the loader: between hashing and
  unpacking nothing else may write the file, and between unpacking and the first
  instruction nothing else may write the kernel. *VM18.*

### 5.3 What is proved, what is checked, what is trusted

| Tier | What | How it is assured |
|------|------|-------------------|
| **Proved** | The kernel. The proved cores: syndrome and instruction decode, the device bus's address decode, the guest-memory range translator, the distributor, the PSCI state machine, the system-register emulation table, the virtio-mmio transport, the virtqueue walker, each device's configuration-space machine, the ELF and device-tree codecs, the manifest validator, SHA-256. Lean-gz's gzip decoder (D23) | Lean theorems (T1–T8). A core allocates nothing and has no `unsafe` |
| **Checked** | The shells: volatile guest-memory copies, register access, syscall stubs, ring memory shared with another domain, the run loops that call cores in order | Small and decision-free by construction (below); one `unsafe` idiom per module with its safety argument; differential tests against the specifications' executable forms; in-tree generators that drive shells and cores with adversarial inputs, with the Lean specification as the oracle (VM20) |
| **Trusted** | `rustc` and LLVM; Lean's compiler and the C compiler behind it (or, under D2's alternative, the Rust-to-Lean translator); the Lean kernel; the hardware meeting the stage-2 and GIC contracts; the Pi 5 firmware and its signed boot | Stated in `docs/CLAIM_EVIDENCE_INDEX.md`, each with what would falsify it |

**Shells cannot decide, by type.** A rule that "shells take no decision on
guest data" would be a convention if a scanner enforced it, so the type
system enforces it instead (VM2.7). Every value read from memory a guest or
another domain can write has the type `Untrusted<T>`. The type implements no
comparison, no arithmetic, no conversion and no formatting, and its content
can be taken out only by a core, through a sealed interface. A shell can move
an `Untrusted<T>` and hand it to a core; it cannot write an `if` over one,
index with one or copy a length from one. What a core returns is an ordinary
value, already validated, and its Lean theorem says what "validated" means.

### 5.4 Layout

```
Odo/
├── lakefile.toml, lean-toolchain     Lean pinned to seLe4n's toolchain
├── Odo/
│   ├── Decode/, …     A directory for each thing specified: Arm syndromes,
│   │                  GICv2, timer, PSCI, virtio, the manifest and its policy
│   │   ├── Spec.lean        what it does
│   │   ├── Impl.lean        the core, the code that runs
│   │   ├── Refinement.lean  T3 and T4: the core against its specification
│   │   └── Theorems.lean    what else is proved
│   └── System/        T5–T8, in the same layout; the only part that imports SeLe4n
├── rust/
│   ├── odo-rt              runtime for a seLe4n user program
│   ├── odo-init            the initialiser
│   ├── odo-types           typed identifiers, `Untrusted<T>`
│   ├── odo-core-*          the cores' Rust faces (decode, guestmem, vgic,
│   │                       psci, sysreg, virtio-mmio, virtqueue, manifest,
│   │                       sha256, …)
│   ├── odo-kernel-loader   hashes, unpacks and places a guest's kernel
│   ├── odo-monitor         the monitor: shells and the run loop
│   ├── odo-virtio-*        device backends
│   ├── odo-driver-*        native drivers
│   ├── odo-manager         VM lifecycle
│   └── odo-supervisor      restarts the manager
├── docs/                   spec, planning, debt register, claim index
├── scripts/                tiered gates, mirroring seLe4n's
└── tests/                  suites, fixtures, guest images
```

Memory is the [memory plan](ODO_MEMORY_PLAN.md)'s (WS-MM): grants, slot pools
and the region heap, and the rows below that they join.

Nothing outside `Odo/System` imports seLe4n, so a core's proof builds without
the kernel's 700,000 lines. `lakefile.toml` pins seLe4n by commit.

### 5.5 Where the time goes, and the design's answer

| Cost | Answer | Phase |
|------|--------|-------|
| Second-stage TLB misses | 2 MiB and 1 GiB block mappings; three-level walk (D6); VMID-tagged entries so a world switch flushes nothing | VM6, VM19 |
| World switch | Save and restore only what the incoming context can observe; lazy FP/SIMD; the list registers and timer in the kernel (D7) | VM7, VM8 |
| Exits to the monitor | A minimal trap set, so a booted Linux exits mainly for I/O; `WFI` and the virtual timer never leave the kernel (D7) | VM7–VM9 |
| Cost of one exit | One IPC round trip (D8) on the kernel's composed `ReplyRecv` path; no lock in the monitor (D9) | VM9, VM12 |
| Interrupt injection | Hardware-linked list registers for passthrough interrupts, so the guest's end-of-interrupt does not trap | VM8, VM17 |
| virtio notifications | Doorbells and interrupt line capabilities, so neither direction wakes the monitor (D11); event suppression (`EVENT_IDX`), batching, packed queues; backends poll while busy | VM8, VM9, VM15, VM19 |
| Copies on the I/O path | At most the guest's own bounce copy (D10); none when the manifest opts a VM in to a mapped backend | VM15 |
| Scheduling | A scheduling context per VCPU; pinning; an idle guest's VCPU is blocked in the kernel, not spinning | VM14 |

Every row of this table has a measurement in VM19 with a budget that becomes
a gate, taken first under rpi5_machine with deterministic instruction
counting and then on the board.

## 6. Schedule and stated parallelism

Phase numbers are the order of execution. The only work that may overlap is
what this section names; everything else is sequential.

```
VM1 ─ VM2 ─┬─ VM3 (specifications) ────────────────────────┐
           ├─ VM10 ─ VM11 (runtime, manifest, initialiser) ─┤
VM4 ─ VM5 ─ VM6 ─ VM7 ─ VM8 ─ VM9 (kernel) ─────────────────┴─ VM12 ─ VM13 ─ VM14
   ─ VM15 ─ VM16 ─ VM17 ─ VM18 ─ VM19 ─ VM20 ─ VM21
```

- **Three tracks may run side by side until VM12**, because they are in
  different repositories and share no file: the emulator and kernel track
  (VM4–VM9), the specification track (VM3), and the user-level track (VM10,
  VM11). Within a track the order is strict. VM1 and VM2 come before all of
  them in Odo; VM4 does not depend on VM1.
- **The cores of VM12 to VM15 may be written and proved ahead of their
  phases**, on the specification track, because each needs only VM3's finished
  specifications and VM2's way to link a core. They are the cores of VM12.1 to
  VM12.3, VM12.5 to VM12.9, VM13.1, VM13.2, VM13.4, VM14.3 and VM15.1 to VM15.3,
  taken in that order; VM15.8's tests come with VM15.2. The core of VM16.7, a disk's
  requests, follows them, so that Linux can use a disk on the test bench (D31), and so does that of VM16.8, the
  switch, with VM16.9's network device, so that two Linux can talk there. So do the console, the
  random numbers and the clock of VM16.3, VM16.4 and VM16.11, so that a test can log in there. What is left of each
  row, the shell that uses its core on a running guest, stays in its phase, and
  the row closes there. This takes
  the time VM11.4 to VM11.8 and VM11.11 spend waiting for seLe4n (X9 and
  X14; X13 is met). The specifications and cores of VM16.17 to VM16.21 (the desktop) may
  be written ahead in the same way, in their order.
- **The shells of VM12 and VM13 may run ahead of the kernel on the test bench** (D31), in their
  order, and so may what VM14.3 to VM14.5 and VM14.7 need of the monitor, and what serves a
  guest's devices, draws the windows and says who hears in VM16.3, VM16.4, VM16.6 to VM16.12, VM16.16 and VM16.23 to VM16.25, and so may the parts of VM18.2, VM18.3, VM18.5 and VM18.7 that
  need no manager: a guest's life, its pause and its restart. Each row still closes with a guest under seLe4n.
- **Within VM16**, the device groups (console, entropy, block, network,
  socket, clock and watchdog, desktop) may run in parallel once VM15 is closed. Rows
  inside a group are sequential.
- **VM4.9** is a hardware experiment. It may run at any time before VM17
  and does not hold up VM5.
- **Stretch rows** may be deferred past VM21 as registered debt, each with an
  owner and a closure target.

The milestones:

| Milestone | Reached at | Evidence |
|-----------|-----------|----------|
| **M1** Kernel resident at EL2 | VM5 | every existing seLe4n gate passes with the kernel at EL2 on `raspi5b` |
| **M2** First guest instruction | VM8 | a guest's `HVC` and a trapped access reach a user-level handler and return, under QEMU, allocation-free |
| **M3** Linux to a shell, one VCPU | VM13 | Raspberry Pi OS kernel boots to an initramfs shell on the development console |
| **M4** A useful guest | VM16 | four VCPUs, root file system on virtio-blk, two VMs exchanging packets |
| **MD** A desktop | VM17 | two VMs in windows on one screen, with a USB keyboard and mouse |
| **M5** Isolation proved | VM20 | T1–T8 closed; the claim index has no open row |
| **M6** On the board | VM21 | the full gate set passes on a Raspberry Pi 5 |

## 7. What the plan needs from outside itself

| ID | Need | Needed by | State at baseline |
|----|------|-----------|-------------------|
| X1 | A slot in seLe4n's queue for the kernel phases, and their registration in seLe4n's `docs/REGISTERED_DEBT.md` and `WORKSTREAM_CONTEXT.md` under these row IDs | VM5 | not registered; seLe4n's queue after WS-SX is WS-KI, WS-PK, WS-CK, WS-CV's closure, WS-CB, WS-FZ, with WS-SM and WS-BP in flight |
| X2 | A seLe4n root task that starts separately built user programs | VM10.4, VM10.8, VM10.9 | absent (F6); owned by seLe4n's SM10 |
| X3 | seLe4n's SMP closure, for guests on more than one core | VM14 | in flight (WS-SM) |
| X4 | rpi5_machine's RP1 model (its M5), USB included | VM17.5–VM17.11 under emulation | met at `0da91e0`, with Ethernet and both USB controllers. M5 is done at `1d0ec36`, with RP1's own DMA controller deferred, which no row needs; some details are assumptions until they are compared with a real board |
| X5 | A Raspberry Pi 5 with a serial console, for the rows marked *track H* | VM4.7, VM4.9, VM21 | owner's |
| X6 | seLe4n's Rust Lean runtime as a crate a user program can link | VM2.3 | met by `sele4n-lean-runtime` (its v0.37.195), which is GPL-3.0-or-later |
| X7 | Cada's proved block tree, slot pool and region heap (D19) | MM1.3, then VM10, VM11, VM15 | delivered; the memory plan's §6 lists each part |
| X9 | Non-interference for the observer's own steps. seLe4n's `NonInterferenceTrace` admits only steps an observer cannot see; T6 follows two VMs that both run, so it also needs that a step the observer takes from two low-equivalent states ends in low-equivalent states, for every step, and that the facts each link of a trace asks for (`bindingLabelsEqual` among them) follow from the kernel's invariant | VM11.11 for native steps, VM20.2 for guest steps | partial: two-run theorems exist for some operations (the notification lend, the domain switch), and none composes them over a trace |
| X10 | More than two mutually isolated security labels. seLe4n's flow checks and its non-interference theorems use a label with four values, of which one pair alone has no flow in either direction, so T6 can speak of at most two VMs isolated from each other | VM11.2 for the labels a manifest may give, VM11.11, VM20.2 | absent; seLe4n has a policy type over any number of domains (`DomainFlowPolicy`), but its kernel entries reach that only through the four-valued label |
| X11 | Budgets admitted per core: seLe4n admits a budget only if all of them together stay within one core | VM11.2, VM14.2 | registered in seLe4n as CB5.2; met in seLe4n `v0.37.190`, which sums no budgets |
| X12 | Guest debug exceptions left in the guest (D22): `MDCR_EL2.TDE` clear by default and set only for the VCPUs of a VM created as debugged, fixed for the VM's life. `TDA`, `TDOSA` and `TDRA` set explicitly, because `TDE` no longer implies them. `MDSCR_EL1` held at zero while a guest that is not debugged runs, because its reset value is unknown and the guest cannot clear it | VM7.3, and the first Linux guest (VM12) | absent; seLe4n's VZ4.4 lists `TDE` among the bits set for every guest |
| X13 | A call that sets a thread's registers: its entry point, its stack and its first argument (seL4's `TCB_WriteRegisters`). Without it the initialiser can build a program's address space and never start it | VM11.4, VM11.7 | met in seLe4n `v0.38.17`: `tcb_write_registers`, `tcb_read_registers` and `tcb_copy_registers` |
| X14 | Labels for a manifest's domains. seLe4n takes an object's label from the untyped it was made from, by ranges of object ids fixed when the kernel starts, and those ranges are compiled in for two domains. The manifest's domains must reach that configuration, and the initialiser needs an untyped in each domain's range | VM11.4, VM11.5 | ranges have landed (SX53.1), for the two built-in domains; no way to configure them from a manifest |
| X15 | Lean-gz's proved gzip decoder (D23) | VM12.8 | delivered |
| X16 | A way for a program to clean its own pages to the point of coherency: `DC CVAC` allowed in user programs (`SCTLR_EL1.UCI`), or seL4's `ARMPageClean_Data`. A guest starts with its MMU off and reads past the cache, so without it a guest may run bytes other than those that were loaded and hashed. And a frame the kernel cleared stays cleaned to memory before a guest gets it, when clearing moves out of the carve (seLe4n's VZ5.20) | VM12.8's shell, VM12.12, VM18.4 | met in seLe4n `v0.38.12`: seL4's clean, invalidate and unify calls on a page and on an address space, each within one page, and `page_get_address`. A carve cleans what it clears to the point of coherency |
| X17 | A call by which the holder of an untyped learns where its memory starts, how large it is and whether anything was carved from it, and which tells an empty slot from a full one. It changes nothing and tells the holder only of what it holds. seL4 says the first two only once, in its boot information | MM6.5 | met in seLe4n `v0.38.25`: `untyped_describe` and `cnode_slot_occupied`. The free index says whether anything was carved since the last reset, and not whether any of it is left; the memory plan's §4.8 says what follows |
| X18 | A way for a native driver to share RAM with a device that does not snoop the caches: uncached RAM under a right of its own, or X16's cleaning with an invalidate beside it. No device tree file for the Raspberry Pi 5, in Linux or in Raspberry Pi's kernel, says `dma-coherent` | VM16.5, VM17.4, VM17.7, VM17.8, VM17.12, VM17.13, VM17.14 | half met: X16's calls clean and invalidate, which is enough for the SD card, USB and NVMe. seLe4n registers uncached RAM as a workstream of its own (WS-UR), after WS-CB and before its v1.0.0. Ethernet needs uncached RAM, because several descriptors of the GEM's rings share a cache line of 64 bytes and both sides write them; this follows from the descriptor layout and was not seen on a board |
| X19 | rpi5_machine's model of the framebuffer that the firmware allocates (its WS8.1) | VM16.22, VM16.25 | met at `1d0ec36`, and before it at `0da91e0`: a frame of up to 3 MiB, all of 1024 by 768 at 32 bits. Open of WS8.1 is only Linux's `simplefb`, which no row needs |
| X20 | odo-drive's proved drivers for USB with disks, Ethernet, SD cards, NVMe disks, serial ports and random numbers (D30), and what confines a device: the windows of the external connector's bridge, and an SMMUv3 | VM16.1, VM16.4, VM16.5, VM17.4, VM17.7, VM17.8, VM17.9, VM17.12, VM17.13, VM17.14 | met at `11c9400` (v0.1.21): all are done, run on emulated machines and not on a real board. USB needs 0.1.20 or later, and the SMMU 0.1.19 or later. seLe4n plans to require the library `OdoDrive` too, at the commit that Odo pins (its VZ8.3); from then on the two pins move together |
| X21 | In a release build seLe4n gives up the Raspberry Pi 5's debug port for good before the first program can have it: it prints nothing there any more, errors included, and a program can be given the port's registers and interrupt. By odo-drive's duty C18 the port has one owner. A build option for debugging leaves the port with the kernel (D35). Until seLe4n has this, no component maps the port | VM10.9, VM16.1 | absent: the kernel prints there while programs run, and its boot hands out no memory over a device that it drives (`kernelDevices`), so no program can map the port today |

The kernel phases change seLe4n's ABI surface. They should open after WS-SX
closes, so that the hypervisor labels are added to a settled table once.

## 8. The phases

Row columns: **Needs** lists the lower-numbered rows a row consumes beyond the
row directly above it. **Done when** is the acceptance check; where it names a
theorem, the theorem is stated and proved in that row. Sizes: **S** is a
single small change, **M** a few days of focused work, **L** a week or more.
An **L** row is split when it opens if its first measurement says so, and the
split renumbers the rows after it.

### VM1 — Foundations (`Odo`)

This phase lands as v0.1.0. It contains no core and no monitor: VM2 builds the
first core, VM10 the runtime and VM12 the monitor. A row is closed when its
*Done when* holds.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM1.1 | Repository rules: `CLAUDE.md` (D16), the §5.4 layout, licence headers, contribution guide | — | the files exist and the layout matches §5.4 | S |
| VM1.2 | Toolchain pins: Lean at seLe4n's version, Rust pinned with the bare-metal target, a setup script that verifies every installer's checksum | VM1.1 | a fresh clone builds with one command | S |
| VM1.3 | Lake project whose libraries are `Odo.Spec`, `Odo.Core`, `Odo.Refinement` and `Odo.System`, seLe4n pinned by commit and imported only by `Odo.System`; the axiom audit of D16 | VM1.2 | a gate derived from Lake's own import graph fails when anything but `Odo.System` reaches a `SeLe4n` module; a planted `sorry` fails the audit | M |
| VM1.4 | Cargo workspace: `panic = "abort"`, overflow checks in release, `odo-types` with the typed identifiers, and the dependency gate of D17 over `cargo metadata` and Lake's manifest | VM1.2 | adding any crate or Lake package that is not in tree or the pinned seLe4n fails the hygiene tier | S |
| VM1.5 | Tiered gates as in seLe4n: hygiene (no `sorry`/`axiom` over the code view, identifier naming, version sync), build, tests, invariant surface; pre-commit hook | VM1.3, VM1.4 | each gate is shown failing on a change that breaks its relation while keeping its token | M |
| VM1.6 | CI: pinned actions, Lean lane, host Rust lane, cross-build lane, a cached seLe4n build keyed by its commit | VM1.5 | a pull request runs all lanes; the seLe4n dependency does not rebuild when its pin is unchanged | M |
| VM1.7 | `docs/THREAT_MODEL.md`: the adversaries (a malicious guest, a compromised monitor, a compromised backend or driver, a hostile peer VM, a malformed manifest) and what is out of scope (physical access, firmware, the hardware) | VM1.1 | each adversary maps to the theorem or gate of §5 that answers it, or to a registered gap | M |
| VM1.8 | `docs/CLAIM_EVIDENCE_INDEX.md`, `docs/REGISTERED_DEBT.md`, a specification skeleton, and one decision record per D1–D17 with its default | VM1.7 | every decision has a record; the debt register has its first rows (X1–X6) | S |

### VM2 — The verification pipeline (`Odo`)

This phase builds the path from a Lean theorem to running code once, on one
small core, and measures it before any other core is written.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM2.1 | Pilot specification: the data-abort syndrome (`ESR_EL2` exception class, `ISV`, access size, sign extension, register, direction, fault status) in Lean, written from the architecture manual | VM1 | the specification has an executable decoder and vectors generated from it | M |
| VM2.2 | Pilot core in Lean (`Odo.Core.Decode`): the decoder in its fast form, on machine words, building no heap cell, with its `_eq` proof to VM2.1 | VM2.1 | `decode_eq_spec`, and the function is total | M |
| VM2.3 | Link it: the compiled core in a `no_std` Rust program (through the Lean runtime, X6, only if the compiled core calls it), with `odo-core-decode` as its safe Rust face. The export's C signature is checked against the Rust declaration by a layout test, as seLe4n's `sele4n-lean-boundary` does | VM2.2 | the linked pilot passes VM2.1's vectors on the host and on the bare-metal target | L |
| VM2.4 | Allocation gate: a core is linked alone, so one that refers to the runtime's allocator does not build; a counter around each call is added with the first core that needs the runtime (X6) | VM2.3 | the pilot links alone; a planted allocation fails | S |
| VM2.5 | Differential harness: every specification's executable form emits fixture vectors; tests replay them against the linked code; an in-tree deterministic generator produces adversarial inputs for the same pairing | VM2.3 | the pilot runs under it; a deliberately wrong decoder is caught | M |
| VM2.6 | Measure the pilot: instructions per call across the boundary under QEMU's exact instruction counting on a Cortex-A76, against the same decoder written directly in Rust | VM2.4 | a number, recorded, with the budget a core call may cost | S |
| VM2.7 | `Untrusted<T>` in `odo-types` and the sealed interface cores receive it through (§5.3) | VM1.4 | compile-fail tests: a shell that compares, indexes with, or converts an `Untrusted` value does not build | M |
| VM2.8 | **Confirm or change D2.** The default stands if VM2.6 is within budget. If it is not, the Aeneas form is piloted on the same core: translation pinned and reproducible, the generated Lean building beside seLe4n's toolchain without Mathlib, refinement proved; the owner then decides with both measurements and the tool cost in front of them | VM2.6 | a decision record; the core rows of later phases take the decided form. *Outcome: the default stands (`docs/DECISIONS.md`, D2)* | S, or L if the alternative is piloted |

### VM3 — Guest architecture specifications (`Odo`, Lean only)

Specifications are written from primary sources and reviewed against them.
Each has an executable form and feeds VM2.5's harness.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM3.1 | Exit classes: every `ESR_EL2` exception class a guest can raise under the fixed trap configuration, each mapped to an exit kind, with the remainder mapped to one "unknown" kind | VM2.1 | the classification is total and `decide`-checked over all 64 classes | M |
| VM3.2 | Guest physical memory: a map of typed regions, and an access (address, width, direction) resolved to a region or refused | — | `resolve_in_bounds`: an accepted access lies wholly in one region; no arithmetic wraps | S |
| VM3.3 | GICv2 distributor: the register map and state (enable, pending, active, priority, target, configuration, software-generated interrupts) | — | the register machine is total; reserved registers read zero and ignore writes | L |
| VM3.4 | GICv2 delivery: which interrupt a virtual CPU interface should see next, given distributor state and the list registers | VM3.3 | `selected_is_highest_pending_enabled` | M |
| VM3.5 | Generic timer: the virtual and physical timer conditions, the counter offset, the deadline of an enabled timer | — | `deadline_correct`: the timer condition first holds at the computed deadline | S |
| VM3.6 | PSCI 1.1 and SMCCC 1.1: function identifier decode, the per-VCPU power state machine, the return codes | — | the machine is total; every state has a defined answer to every call | M |
| VM3.7 | System register emulation: for each trapped encoding, its class (identification register view, read-as-zero, write-ignored, undefined) and the feature fields hidden from guests | VM3.1 | every trapped encoding has exactly one class; hidden features are a stated list | M |
| VM3.8 | virtio-mmio transport: device status, feature negotiation, queue configuration | — | the status machine refuses every out-of-order transition the virtio specification forbids | M |
| VM3.9 | Split virtqueue: the available and used rings and descriptor chains, over guest memory that **may change between any two reads** | VM3.2 | a chain is accepted only if it is in bounds, acyclic and no longer than the queue; the statement holds for adversarial memory | L |
| VM3.10 | Device formats: console, block, network, entropy and socket configuration spaces and request headers | VM3.8 | each request format has a total parser specification | M |

### VM4 — Virtualisation fidelity of the emulated board (`rpi5_machine`)

The kernel phases are gated under emulation, so the emulated board must first
be shown to behave as the architecture says where they depend on it. Each row
is a bare-metal test in rpi5_machine's suite, run at EL2 on one to four cores.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM4.1 | Host extensions: with `E2H` and `TGE` set, an EL0 payload runs under the EL2&0 regime; the redirected register names reach the EL2 registers; the timer the redirected names program raises INTID 26 | — | the test passes on `raspi5b` and on `virt` | M |
| VM4.2 | Second stage: a payload at EL1 under a stage-2 table; a stage-2 data abort arrives with a valid syndrome and the faulting guest physical address | — | reads and writes of each width decode to the expected syndrome | M |
| VM4.3 | VMID-tagged translation: two stage-2 tables with different VMIDs do not see each other's cached translations; invalidation by address and by VMID | VM4.2 | the test fails if either invalidation is skipped | S |
| VM4.4 | Virtual interrupt interface: an interrupt placed in a list register is acknowledged and completed by the payload through the virtual CPU interface; the maintenance interrupt fires on the conditions the kernel will enable; a hardware-linked entry deactivates its physical interrupt | — | each condition has a test | M |
| VM4.5 | Timers under a guest: the virtual timer with a counter offset; trapping of the physical timer and counter | VM4.2 | the payload observes the offset; a trapped access reaches EL2 with the right syndrome | S |
| VM4.6 | Trap controls: each `HCR_EL2`, `MDCR_EL2` and `CPTR_EL2` bit the kernel will fix for guests, listed in this row, traps what the manual says and nothing the kernel relies on running free: `HCR_EL2` `VM`, `IMO`, `FMO`, `AMO`, `TSC`, `TWI`, `TIDCP`, `TID3`, `TACR`, `TSW`, `TLOR`; `MDCR_EL2` `TDE`, `TDA`, `TDOSA`, `TDRA`, `TPM`, `TPMCR`, `HPMN`; `CPTR_EL2` FP; `CNTHCTL_EL2`'s two (VM4.5). `SWIO`, `BSU`, `TTA` and `TAM` have no effect the Cortex-A76 shows, and `FB` needs a guest on two cores (VM14); a guest's `BRK` reaches its own EL1 with `MDCR_EL2.TDE` clear and `TDA` set (D22) | VM4.2 | one test per bit | M |
| VM4.7 | Identification registers a guest will be shown, compared with a probe of a real board (*track H*, X5) | — | differences are fixed in the model or recorded as provisional values in rpi5_machine's plan | S |
| VM4.8 | Fix whatever VM4.1–VM4.7 find; move seLe4n's pinned rpi5_machine commit, to `1d0ec36` or later, which corrects QEMU's GIC-400 virtual interface registers | VM4.1–VM4.7 | seLe4n's QEMU lanes pass on the new pin | M |
| VM4.9 | **Decide F5** (*track H*, X5): on a real board, narrow a root complex's inbound window and attempt transfers from each RP1 master to addresses outside it; make the model behave as the board does. Do the same with an NVMe disk behind the external connector's root complex, with odo-drive's board test, which sends the disk outside of its windows; it is a second result, since the two need not agree. The disk's result is what D32 waits for: the windows can confine it, as an SMMUv3 can on another board, and only a real board can confirm it (F5) | — | both results are recorded in the claim index and D12 takes one branch | M |

### VM5 — The kernel resident at EL2 (`seLe4n`)

No virtualisation yet: this phase moves the kernel and proves nothing was
lost. It is the smallest change that makes every later kernel row possible.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM5.1 | Model: the exception-level type gains the hypervisor level as a level the kernel can occupy; `exceptionLevelFromSpsr` stops collapsing it; the boot contract records the level the kernel was entered at and whether the host extensions are present | VM4.8, X1 | every theorem over the exception model is restated and proved; no behaviour changes on an EL1 entry | M |
| VM5.2 | Boot: when entered at EL2 on a core with the host extensions, stay there (`HCR_EL2 = RW, E2H, TGE`; `CPTR_EL2` and `CNTHCTL_EL2` in their host-extension layouts); secondaries the same; the EL1 entry path is untouched | VM5.1 | `raspi5b` reports the kernel at EL2 on all four cores | M |
| VM5.3 | Vectors and trap decode re-read at EL2: the syndrome classes of native EL0 exceptions under `TGE`; each redirected register the HAL uses is listed with the register it reaches | VM5.2 | the list is a table in the HAL the cross-build gate checks against the disassembly | M |
| VM5.4 | Timer: the kernel's timer interrupt is INTID 26 at EL2 and INTID 30 at EL1, a boot fact read by the Lean platform binding and the HAL from one owner | VM5.2 | the timer gates pass at both levels; neither side holds a second copy of the number | S |
| VM5.5 | Translation: `TCR`, both table bases, ASIDs and every TLB invalidation the HAL issues, re-read for the EL2&0 regime; the shootdown path the same | VM5.2 | the TLB and shootdown gates pass at EL2 | M |
| VM5.6 | PSCI conduit: a boot fact (SMC at EL2), closing seLe4n's registered row that the conduit is inferred | VM5.2 | the row is closed; secondaries start by the recorded conduit | S |
| VM5.7 | FP/SIMD trapping and the lazy switch at EL2; the speculation barriers re-read | VM5.2 | the FP gates and the FP-free object check pass | S |
| VM5.8 | Gates: every QEMU lane runs with the kernel at EL2 on `raspi5b`, and on `virt` both with and without the virtualisation option; the heap gate reads 0 on every entry | VM5.3–VM5.7 | **M1**; fixtures updated with rationale | M |
| VM5.9 | Documentation and registers: specification, claim index, workstream context, debt register | VM5.8 | the documentation rules' list is satisfied in the same change | S |
| VM5.10 | The hypervisor interface (D3), designed whole and landed as types only: every operation, label, fault tag and message layout as Lean definitions that `sele4n-abi` mirrors, with a table comparing each to seL4's nearest operation and saying why it differs. Nothing is dispatched | VM5.9 | the definitions build; the Lean and Rust encodings agree by the existing boundary test; the owner has reviewed the table | L |

### VM6 — Guest address spaces (`seLe4n`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM6.1 | Model: the stage-2 descriptor (access permissions, execute-never, memory attributes, access flag; table, block and page forms), its encoding and decoding | VM5.10 | `stage2Descriptor_roundTrip` | M |
| VM6.2 | Model: the guest space object (D4): root table, VMID as a code word, its lock kind in the kernel's lock hierarchy; object type tag; carve size (D6) | VM6.1 | the object is carved from an untyped; the carve's cell pin is recorded | M |
| VM6.3 | VMIDs: a fixed pool sized from the identification register, assigned when a guest space is created and released when it is deleted; no rollover | VM6.2 | `vmidUnique`: no two live guest spaces share a VMID | M |
| VM6.4 | Operations (not yet dispatched): map and unmap a 4 KiB frame at a guest physical address, and map and unmap intermediate tables, with `guestMappingAdmissible` (D5; device frames only with device attributes) | VM6.3 | each operation is a total function with explicit refusals in seL4's error terms | L |
| VM6.5 | Invariants and their preservation: guest space well-formed; guest memory exclusivity (D5); no kernel memory reachable through any guest space; every teardown path (delete, revoke, untyped reset) leaves no stale mapping record | VM6.4 | each is a conjunct with a preservation theorem for every operation that can touch it | L |
| VM6.6 | TLB model: entries tagged by VMID; the coherence invariant extended; invalidation of one guest address and of one VMID, across cores through the existing shootdown | VM6.5 | the TLB coherence theorems hold with the new entries | L |
| VM6.7 | Information flow: a guest space is observable to its domain only; a non-interference theorem for each operation of VM6.4 | VM6.5 | one `NonInterferenceStep` constructor per operation, each proved | L |
| VM6.8 | Decode and dispatch go live: the labels of VM5.10; the conformance table's rows; `sele4n-sys` wrappers with typed handles | VM6.5–VM6.7 | the negative-state suite refuses every inadmissible mapping; the enforcement-boundary count pins move with rationale | M |
| VM6.9 | HAL: `VTCR_EL2` for D6, stage-2 table writes through the existing physical-write ledger, the invalidation sequences of VM6.6 | VM6.8 | the cross-build gate passes; the sequences match the model's by a derived check | M |
| VM6.10 | QEMU gate: an exerciser builds a guest space and reads its translations back with the processor's own address-translation instruction; the heap gate reads 0, and the carve reads its object's cells | VM6.9 | the gate runs on `raspi5b` and `virt` | M |
| VM6.11 | Frame sizes (D20): a frame is 4 KiB or 2 MiB, a field of the frame object; the 2 MiB carve, on its own boundary; the block descriptor in the second stage and, never executable, in native address spaces, because a monitor maps its guest's RAM too; the invariants of VM6.5 to VM6.7 over both sizes; not dispatched | VM6.10 | `stage2Descriptor_roundTrip` over the block form; every invariant of VM6.5 is preserved at both sizes | L |
| VM6.12 | Clearing in bounded units: a 2 MiB frame's zeroing stops at preemption points and resumes, and no capability to the frame exists until it is whole | VM6.11 | `frameCleared_before_capability`; the longest stretch with interrupts masked is the same for both sizes | M |
| VM6.13 | 2 MiB frames go live: decode, dispatch, HAL and wrappers; a QEMU gate maps 1 GiB into one guest space | VM6.12 | the gate passes on `raspi5b` and `virt` with 512 frames; the heap gate reads 0 outside the carve | M |

### VM7 — The VCPU and the world switch (`seLe4n`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM7.1 | Model: the VCPU object. The guest's EL1 register file as an enumerated type, the virtual processor identity, the bound thread and guest space as code words; every field held by value; its lock kind | VM6 | the object is carved; reading a field allocates nothing | L |
| VM7.2 | Binding: a VCPU binds to one thread and one guest space, in one operation; binding is symmetric; unbinding and every teardown path | VM7.1 | `vcpuBindingSymmetric` preserved by bind, unbind, delete, suspend and revoke | M |
| VM7.3 | The fixed trap configuration: the guest values of `HCR_EL2`, `MDCR_EL2`, `CPTR_EL2` and `CNTHCTL_EL2` are constants of the model, chosen so a guest reaches no debug register and no performance-monitor, implementation-defined or EL2 state. One bit, `MDCR_EL2.TDE`, is chosen per VM when it is created, and is clear unless the VM is debugged (D22, X12). `MDCR_EL2.HPMN` is at least 1: 0 is CONSTRAINED UNPREDICTABLE on the Cortex-A76, which lacks FEAT_HPMN0 | VM7.1 | `guestTrapConfigurationFixed`: no operation changes them; the rationale for each bit is beside its definition | M |
| VM7.4 | Where a thread may return: a thread with a bound VCPU may be resumed at EL1 or EL0 in AArch64; no thread may ever be resumed at EL2, and none in AArch32 | VM7.2 | `noReturnToHypervisorLevel` is a conjunct of the bundle, preserved by every register write an invocation or a fault reply can make | M |
| VM7.5 | Reading and writing a VCPU's registers, in batches named by a mask so a monitor sets up or inspects a VCPU in one call, with field validation, under VM7.4 | VM7.4 | each is total; a write that would break VM7.4 is refused | M |
| VM7.6 | The world switch in the model: which hardware state each core holds for which VCPU; saving, loading and the lazy case where a VCPU stays loaded across a native kernel path | VM7.2 | `worldSwitch_restores`: what a VCPU observes after being switched out and in is what it had | L |
| VM7.7 | Scheduling: a VCPU's thread is an ordinary thread with a scheduling context; migration between cores saves the VCPU first; the per-core invariant suite extended | VM7.6 | the per-core preservation theorems hold; a VCPU is loaded on at most one core | L |
| VM7.8 | FP/SIMD: the guest uses the thread's existing FP context and the existing lazy switch | VM7.6 | no second FP mechanism exists | S |
| VM7.9 | Information flow: VCPU state carries its thread's label and is erased by projection for other observers; non-interference for VM7.2 and VM7.5 | VM7.5 | the theorems, one per operation | L |
| VM7.10 | Dispatch goes live; HAL world switch (register save and restore, entry to the guest), which checks VM7.4 again before every return | VM7.6–VM7.9 | the cross-build and FP-free gates pass; the heap gate reads 0 on a switch in each direction | L |

### VM8 — Guest exits (`seLe4n`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM8.1 | Model: the classification of an exception taken from a guest, total over every syndrome, with one arm for what the kernel does not recognise | VM7 | `guestExitClass_total`; the unrecognised arm carries the raw syndrome | M |
| VM8.2 | A stage-2 abort as a guest-memory exit with the guest physical address, in the message layout of D8 | VM8.1 | the layout is one definition both the model and `sele4n-abi` read | M |
| VM8.3 | A trapped instruction (system register, `HVC`, `SMC`, unrecognised) as a guest-instruction exit, in the layout of D8 | VM8.1 | as VM8.2 | M |
| VM8.4 | The reply: at most one general register, named by the fault's own syndrome and not by the reply, and a program-counter advance of zero or one instruction | VM8.2, VM8.3 | a reply cannot write a register the exit did not name, nor break VM7.4 | M |
| VM8.5 | The doorbell (D11): a guest space holds a fixed-capacity table of guest address ranges, each bound to a notification and a badge by a capability-checked operation. A guest write to a registered range signals the notification, advances the guest past the instruction and resumes it, with no exit to the monitor | VM8.1 | the lookup's step count is bounded by the table's capacity; registration over a mapped range, or by a caller without the notification's send right, is refused | L |
| VM8.6 | Proofs: preservation of the bundle and non-interference for exit delivery, reply and the doorbell (a doorbell is a signal from the guest's domain to the notification's, admitted only where the flow policy permits it), reusing the fault and notification IPC theorems; all in place | VM8.5 | the theorems; the state-hold and allocation gates pass on the compiled forms | L |
| VM8.7 | The guest step in the model: a guest running between two exits is an adapter step that can change only memory its guest space maps writable and its own VCPU, under a named stage-2 contract of the platform binding | VM8.1 | `guestStep_confined`, and its non-interference theorem (T2) | L |
| VM8.8 | The entry goes live: the HAL distinguishes an exception from a guest from one from a native thread by the state the core has loaded; the fault entry in Lean is extended | VM8.6, VM8.7 | the cross-build gate passes | M |
| VM8.9 | QEMU gate: an exerciser guest issues `HVC` and touches an unmapped address; an exerciser handler receives each exit, replies, and the guest observes the reply; a guest write to a doorbell wakes a waiting thread without the handler running | VM8.8 | **M2**; the heap gate reads 0 on every new entry | M |
| VM8.10 | `sele4n-sys` types for exits and replies; the conformance table's rows | VM8.9 | host and cross tests | S |

### VM9 — Virtual interrupts and time (`seLe4n`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM9.1 | Model: the virtual interface state in the VCPU (list registers, sized by the platform; priority mask; active priorities), with the list-register encoding | VM8 | `listRegister_roundTrip` | M |
| VM9.2 | Interrupt injection (identifier, priority, group), with explicit refusals; injection into a VCPU loaded on another core uses the existing cross-core seam | VM9.1 | `listRegistersWellFormed`: no virtual interrupt is present twice | L |
| VM9.3 | A bounded overflow set in the VCPU, ordered by priority, refilled into free list registers on entry (D7) | VM9.2 | the refill's step count is bounded by the set's fixed capacity; injection past capacity is an explicit refusal | M |
| VM9.4 | The maintenance interrupt as an exit to the VCPU's handler, only for the conditions VM9.3 cannot serve | VM9.3 | the conditions are enumerated; each has a negative test | M |
| VM9.5 | The virtual timer: its control, compare value and counter offset are VCPU state, switched with it; its interrupt is delivered to the loaded VCPU in the kernel (D7); an acknowledged event exit for the private interrupts a monitor asked to see | VM9.2 | `virtualTimer_delivered`: an enabled, unmasked timer whose deadline passed has its interrupt pending | L |
| VM9.6 | `WFI`: a guest that waits is blocked in the kernel until a virtual interrupt is deliverable or a deadline passes; one settable deadline per VCPU serves the virtual timer and a monitor's emulated timer | VM9.5 | `waitingVcpu_wakes`: a blocked VCPU with a deliverable interrupt is runnable; the core's idle counter advances while a guest is idle | L |
| VM9.7 | Hardware-linked interrupts: a physical line whose handler capability the monitor holds is injected linked, so the guest's completion deactivates it without a trap | VM9.2 | the link is an invariant between the IRQ node and the list register; unlinking on every teardown path | L |
| VM9.8 | The virtual interrupt line capability (D11): a capability naming one VM and one virtual interrupt, minted only by the holder of that VM's VCPUs, whose single operation raises or lowers that interrupt. A backend holding it can raise no other interrupt and touch no other VM | VM9.3 | `interruptLine_confined`: invoking the capability changes only the pending state of its own interrupt in its own VM; routing to a VCPU is the VM's recorded target | L |
| VM9.9 | The SMCCC architecture workarounds answered in the kernel; branch-predictor hardening on a switch between VCPUs of different domains (D14) | VM9.2 | a guest's discovery call reports them; the hardening sequence is on the path the model marks | M |
| VM9.10 | Information flow for VM9.2–VM9.9. The per-VCPU counter offset gives each domain its own virtual time, which seLe4n's partition plan names as the closure of its machine-timer channel for guests | VM9.9 | one theorem per step; the covert-channel registry updated | L |
| VM9.11 | Closure: every hypervisor invariant is a conjunct of `proofLayerInvariantBundle`, established by boot and preserved by every step; T1 and T2 stated as named theorems | VM9.10 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VM9.12 | Decode and dispatch of VM9.2–VM9.8 go live; HAL: the virtual interface driver, the maintenance and virtual-timer interrupts | VM9.11 | the cross-build gate passes | M |
| VM9.13 | QEMU gates: injection, the timer, an idle guest, VCPUs on four cores; rpi5_machine's interrupt and timer tests run as guests | VM9.12 | every gate on `raspi5b` and `virt`; the heap gate reads 0 | L |
| VM9.14 | Documentation, registers, version; seLe4n's README and specification describe the hypervisor surface | VM9.13 | the documentation rules' list is satisfied | S |

### VM10 — A runtime for seLe4n programs (`Odo`)

May run beside VM4–VM9 (§6). Needs only the kernel as it is, plus X2.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM10.1 | `odo-rt`: entry, stack, a panic handler that reports and stops the component, no global allocator (D18) | VM2 | a component with an empty main builds for the bare-metal target and links nothing third-party | S |
| VM10.2 | Capability slots: a fixed-capacity typed slot table over `sele4n-sys`'s handles; a slot's type is fixed at compile time | VM10.1 | compile-fail tests for a handle of the wrong type; exhaustion is an explicit error | M |
| VM10.3 | Message codecs: typed encode and decode of IPC messages, as a core with a round-trip theorem | VM10.1 | `message_roundTrip` for every message type | M |
| VM10.4 | The event loop: wait on a notification and an endpoint, dispatch by badge; the passive-server pattern of D9 | VM10.3 | two test components exchange calls with scheduling-context donation | M |
| VM10.5 | Shared regions: the one type through which memory shared with another domain or a guest is read and written, volatile, yielding `Untrusted<T>` | VM2.7, VM10.1 | this module is the only place the shared-memory `unsafe` idiom appears, by a census gate derived from the compiler's output | M |
| VM10.6 | ELF: a core that parses the subset Odo's own programs use into a list of segments | VM10.1 | accepted segments are in bounds and disjoint; the parser is total on arbitrary bytes | M |
| VM10.7 | The boot bundle: a fixed-layout archive of component images, guest images and the manifest, built by an in-tree host tool, and a core that indexes it | VM10.6 | the index core is total; a truncated or overlapping bundle is refused | M |
| VM10.8 | The test lane: components run on seLe4n under QEMU in CI, fetched at the pinned commits (X2) | VM10.4, VM10.7 | a two-component test passes on `raspi5b` and `virt` | M |
| VM10.9 | A diagnostic channel: fixed-format trace records to a console capability, with no formatting machinery in release builds. What writes them to the board's debug port waits until seLe4n gives that port up (D35, X21) | VM10.4, X21 | a component's trace appears on the serial console | S |

### VM11 — The system description and the initialiser (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM11.1 | The manifest: subjects, domains and permitted flows, memory regions, virtual machines and their VCPUs with budgets and cores, interrupts, channels, devices, images with their hashes, and whether a virtual machine is debugged from outside (D22; no, unless it says so). A fixed binary layout; a readable source form compiled by an in-tree host tool | VM10 | the layout is specified in Lean and the host tool is not trusted: only the binary form is ever validated | M |
| VM11.2 | Specification: `Manifest.wellFormed` (regions disjoint; each interrupt and device has one owner; budgets admissible per core; D5 and D12 respected; channels consistent with the flows) and `policyOf`, the authority each subject is meant to have | VM11.1 | `wellFormed` is decidable; each conjunct has a named refusal | L |
| VM11.3 | The validator core | VM11.2 | `validate_iff_wellFormed`; total on arbitrary bytes | L |
| VM11.4 | The plan core: from a valid manifest, the finite sequence of kernel calls that builds the system | VM11.3, X13, X14 | the plan's length is bounded by the manifest's size | L |
| VM11.5 | T5, first half: running the plan on seLe4n's boot state yields a state where each subject's capabilities are exactly `policyOf` | VM11.4 | `initialDistribution_eq_policy`, over seLe4n's API model | L |
| VM11.6 | T5, second half: from that state, no sequence of kernel steps gives a subject authority outside the closure of `policyOf` under the declared channels | VM11.5 | `authorityConfined`, built on seLe4n's capability authority theorems; cross-subject endpoints carry no grant right unless the manifest says so | L |
| VM11.7 | The initialiser: a shell that issues the plan's calls in order and stops the system on any refusal | VM11.4 | a manifest whose plan the kernel refuses boots nothing | M |
| VM11.8 | The initialiser gives up its authority and stops | VM11.7 | `initialiserHoldsNothing` in the final state | M |
| VM11.9 | SHA-256 as a core (D13) | VM2 | `sha256_eq_spec`; the published test vectors | M |
| VM11.10 | Negative manifests: for each conjunct of `wellFormed`, a manifest that breaks that relation and no other | VM11.3 | each is refused with that conjunct's refusal | M |
| VM11.11 | T6 over native subjects (D21): two subjects of an accepted manifest with no declared flow between them, over any run of the kernel from the initialised state in which both take steps. It fixes T6's form while the kernel's hypervisor steps are still being designed. The two subjects' memory comes from the grants, so its disjointness is Cada's theorem carried through `bootGrants_refine` | VM11.6, MM2.6, MM3.4, X9 | `subjectIsolation`, stated over seLe4n's `SystemState` and `lowEquivalent`; an audit over the compiled proof fails if it does not reach seLe4n's trace theorem and Cada's disjointness theorem, or if a hypothesis is not on its named list | L |

### VM12 — The monitor core (`Odo`)

From here the tracks have joined: this phase needs VM3, VM9 and VM11.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM12.1 | Exit decode: the pilot core extended to every exit kind of VM3.1 | VM3.1, VM9 | `exitDecode_eq_spec` | M |
| VM12.2 | Guest memory: the region table core of VM3.2, and the shell that copies in and out through VM10.5 | VM3.2 | `resolve_in_bounds` holds of the linked core; the shell cannot be called with an unresolved range, by type | M |
| VM12.3 | The device bus: a static sorted table from guest address to device slot | VM12.2 | lookup is total and logarithmic; overlapping devices are refused when the table is built | S |
| VM12.4 | The run loop: receive an exit, decode, dispatch, reply (D8); what happens to an exit nothing claims is manifest policy (inject a fault into the guest, or stop the VM) | VM12.1, VM12.3 | a guest touching an unclaimed address gets the configured outcome and the monitor keeps running | M |
| VM12.5 | Exception injection: the guest-visible state of a synchronous exception delivered to the guest's EL1, as a core | VM12.4 | the state matches the architecture's exception-entry rules, by theorem over a specification of them (`vector_eq_spec`, `status_eq_spec`, `syndrome_eq_spec`) | M |
| VM12.6 | System register emulation (VM3.7) | VM12.4 | `classify_eq_spec`, `view_eq_spec`; a guest reads the identification values the specification lists | M |
| VM12.7 | PSCI and SMCCC for one VCPU: version, features, system off and reset | VM3.6, VM12.4 | a guest's `SYSTEM_OFF` stops the VM cleanly | M |
| VM12.8 | The guest image loader: the arm64 `Image` header as a core; placement of kernel, initramfs and device tree; the kernel's file hashed, unpacked with Lean-gz's decoder if it is a gzip member (D23), and put in guest RAM (`odo-kernel-loader`). The shell cleans the kernel's extent and the device tree to the point of coherency and gives the first processor its first state ([firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §3.2, §3.5) | VM12.2, VM11.9, X15, X16 | placements are in guest RAM, aligned and disjoint, by theorem (`place_good`, `layout_eq_spec`). An accepted file has the manifest's hash, RAM holds the kernel it unpacks to and the layout is right for that kernel (`right_bytes`); only the region and the work area change (`confined`); RAM around an accepted kernel is as it was (`frame`); the work is bounded (`bounded`) | M |
| VM12.9 | The device tree builder: a core that emits the guest's tree from its manifest row | VM12.8 | the output is structurally well formed by theorem, and passes rpi5_machine's schema check in CI (`read_words`, `words_eq`; `scripts/check_device_tree.py`) | L |
| VM12.10 | A development console: transmit-only emulation of one UART data register, of the type `arm,pl011` that lean-boot prints to, enabled per VM in the manifest and absent from release manifests | VM12.4 | a bare-metal guest prints through it | S |
| VM12.11 | Counters: exits by kind, per VCPU, readable by the manager; the measurement harness (instruction counts under rpi5_machine) | VM12.4 | a baseline is recorded for the conformance guests | M |
| VM12.12 | Gate: rpi5_machine's bare-metal tests that need no interrupt controller run as guests | VM12.10 | the tests pass under Odo on `raspi5b` and `virt` | M |

### VM13 — The virtual interrupt controller and timers (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM13.1 | The distributor core (VM3.3), with state in fixed arrays sized by the manifest's interrupt count | VM12 | `distributor_eq_spec`, over runs of any length | L |
| VM13.2 | Delivery: choose what each VCPU should see (VM3.4) and inject it; the kernel's overflow set and maintenance fault (VM9.3, VM9.4) | VM13.1 | `delivery_eq_spec`; a level interrupt lowered before acknowledgement is withdrawn | L |
| VM13.3 | Software-generated interrupts | VM13.2 | a guest's SGI to itself arrives | S |
| VM13.4 | The emulated physical timer, on the per-VCPU deadline of VM9.6 | VM3.5, VM13.2 | `deadline_correct` holds of the linked core | M |
| VM13.5 | The interrupt controller and timer in the generated device tree | VM12.9 | Linux probes both | S |
| VM13.6 | Gate: rpi5_machine's interrupt and timer tests as guests; the Raspberry Pi OS kernel and a mainline kernel boot to an initramfs shell with one VCPU | VM13.5 | **M3** | M |

### VM14 — Multiprocessor guests (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM14.1 | One handler thread and fault endpoint per VCPU; the per-VM passive server owning the shared cores (D9) | VM13, X3 | no state is shared between handler threads except through the server | M |
| VM14.2 | Scheduling: each VCPU's budget, period, priority and core from the manifest | VM14.1 | a VCPU's consumed time, read from its scheduling context, never exceeds its budget per period under load from another VM | M |
| VM14.3 | PSCI processor power states: on, off, suspend, affinity information, with the races the specification defines | VM3.6, VM14.1 | `step_eq_spec`; turning on a processor that is on returns the specified code | M |
| VM14.4 | Interrupts between VCPUs, and injection into a VCPU running on another core | VM14.1 | a guest's inter-processor interrupts arrive under stress | M |
| VM14.5 | Processor identity and topology shown to the guest | VM14.1 | Linux brings up every configured processor | S |
| VM14.6 | Serialisation, stated: because the server takes one call at a time, a VM's trace is a sequential trace of core steps | VM14.1 | the statement is a Lean theorem over the server loop's model | M |
| VM14.7 | Gate: Linux with four VCPUs; a processor off-and-on loop; an inter-processor interrupt stress | VM14.6 | the gates pass on `raspi5b` with four cores | M |

### VM15 — The virtio framework (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM15.1 | The virtio-mmio transport core (VM3.8), in the monitor | VM14 | `transport_eq_spec` | M |
| VM15.2 | The split virtqueue core (VM3.9): each field of guest memory is read once, into a value the core then validates | VM3.9 | `walk_eq_spec` and `walk_bounded` under adversarial memory (T3, T4) | L |
| VM15.3 | Event suppression (`EVENT_IDX`) | VM15.2 | notifications are sent exactly when the specification requires | M |
| VM15.4 | The restricted pool (D10), and the window for a guest whose kernel lacks pools (D27): the manifest's region and which of the two it is, the device tree's marking, and a region table for the backend that holds that region alone. A device with a pool offers and requires `VIRTIO_F_ACCESS_PLATFORM`, its queues are checked against the region, and its node says `dma-coherent` ([firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §3.1, §3.2, §4.1) | VM15.2 | `backendAccess_in_pool`: a backend's every guest access lies in the region; a queue outside it reads back as not ready | M |
| VM15.5 | The control channel: the monitor passes negotiated features and queue addresses to the backend, which validates them against its own region table, and answers a reset once it has let go of every queue. The guest's write is held until then, for a limited time ([firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §3.3) | VM15.4 | a monitor that lies about a queue address cannot make the backend read outside the pool; where status reads 0, the backend holds no queue | M |
| VM15.6 | Notifications without the monitor (D11): when a queue is enabled the monitor registers its notify address as a doorbell bound to the backend's notification, and mints the device's interrupt line capability to the backend; the transport's interrupt status is a word in the control region the backend sets and the guest's read observes | VM15.5 | a buffer round trip runs with zero monitor exits, counted by VM12.11's harness; a backend cannot raise another device's interrupt | M |
| VM15.7 | The backend skeleton: event loop, queue set, a device interface each device core implements | VM15.6 | a test device that echoes buffers | M |
| VM15.8 | Adversarial tests: generators that mutate ring memory between the core's reads, against the specification | VM15.2 | a deliberately double-fetching walker is caught | M |
| VM15.9 | Gate: Linux probes the test device over virtio-mmio and exchanges buffers | VM15.7 | the gate passes with the restricted pool on | S |

### VM16 — Devices (`Odo`)

The groups below may run in parallel (§6). Every device has a core with a
refinement theorem to VM3.10, a backend, a driver where there is hardware, and
a gate with Linux as the guest.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM16.1 | Console: the board's debug UART, by the driver `odo-drive-serial` (X20) in a component. By odo-drive's duty C18 that driver alone has the port, and seLe4n prints on the same one, so nothing maps it before the kernel has given it up (D35, X21). In a debug build the kernel keeps it and the console takes another PL011, which `odo-drive-serial` has to accept; the ones on the 40-pin header are RP1's, and no test of odo-drive has used them. The component is called within 1.4 ms of the interrupt, the time in which 16 more characters come at 115,200 bits a second; what comes later is lost, and the driver says so. The port reaches no memory, so this row does not wait for X18 | VM15, X20, X21 | characters in and out under interrupt, none lost at full speed | M |
| VM16.2 | Console: the multiplexer, one stream per VM and one for diagnostics, with input routed only to the selected VM. A guest's text is hostile: control characters are taken out of it before it reaches a real terminal, since they can give the terminal orders | VM16.1 | no VM receives another's input, by the multiplexer core's theorem; no control character of a VM's reaches the port but the end of a line | M |
| VM16.3 | Console: virtio-console, named by `/chosen/stdout-path` | VM16.2 | Linux logs in on it | M |
| VM16.4 | Entropy: the SoC generator by the driver `odo-drive-random` (X20), and virtio-rng, rate-limited per VM. By odo-drive's duty C18 that driver alone has the chip. No guest gets the chip's words, and none is used as a key. They are mixed with at least one other source by the proved SHA-256 (D33), and the mix seeds one proved generator for each guest. The chip counts for at most 1 bit in each word of 32 until it is measured, and nothing is given out before the first full seed of 256 bits. Open: what the second source is, since what the firmware leaves in the device tree may come from the same chip. The generator is a second use of D13's one function, and no second function | VM15, X20 | a guest's entropy pool is seeded at boot; one VM cannot starve another; `source_keeps` for the chip, and a theorem that nothing goes out before the seed is full | M |
| VM16.5 | Block: the SD host driver, `odo-drive-sd` (X20), as a component, with the addresses it hands the controller computed by a core. It keeps odo-drive's duties C1 to C11, C13 and C14. By C14 it gives the controller's registers a way to pause, by a clock that runs whatever the device does; the driver pauses only while a card starts. It cuts a buffer in two where that crosses a multiple of 128 MiB, which the driver refuses. It starts with the slot fixed at 3.3 volts, which by C11 needs a card whose signals are at that level. Signals at 1.8 volts wait for odo-drive's test on a real board; then C11 has the component switch the slot as the driver says, and Odo decides who holds the registers of those pins, which serve other things too | VM15, X18, X20 | `transferAddresses_in_driverRegion`: every address written to the controller lies in the driver's own region | L |
| VM16.6 | Block: the disk service. Each client VM is given extents by the manifest | VM16.5 | `clientSector_in_extent`: no request reaches outside its client's extents | M |
| VM16.7 | Block: virtio-blk (read, write, flush, capacity, block size and request limits; at least 64 entries a queue; discard as *stretch*). No guest is told that a write is safe before the disk's own flush is done: `FLUSH` ends after it, and for a driver that did not agree to `FLUSH` each write does | VM16.6 | Linux mounts its root file system | M |
| VM16.8 | Network: the virtual switch core. A port for each machine with one address that Odo chose, and the flows the manifest permits between them. It learns no address, so it has no table to fill | VM15 | `forward_respects_flows`; `waiting_bounded`: no port keeps more frames than its room | L |
| VM16.9 | Network: virtio-net without offloads | VM16.8 | two VMs exchange packets | M |
| VM16.10 | Socket: virtio-vsock between VMs and to native services, limited to the manifest's flows | VM15 | a connection the manifest does not permit is refused | L |
| VM16.11 | Clock: a time service over the firmware's real-time clock, and a real-time clock device for guests, a PL031 | VM15 | a guest's wall clock is correct at boot | M |
| VM16.12 | Watchdog: an emulated generic watchdog per VM whose expiry is reported to the manager | VM15 | a guest that stops petting it is reported | M |
| VM16.13 | Gate: a guest with four VCPUs, its root on virtio-blk, a console, entropy and a second VM on the switch | VM16.3, VM16.4, VM16.7, VM16.9 | **M4** | M |
| VM16.14 | Guest firmware (D24): the pinned lean-boot image as a guest. First a device whose interrupt line stays up and one whose line drops early, since QEMU's tests cover only a line that stays up; then a small disk with one UEFI program | VM16.13 | the program prints on the virtio console and the guest powers itself off | M |
| VM16.15 | Gate: Debian 13, Ubuntu 24.04 and Fedora 45 from their unmodified disk images, Ubuntu with a pool and the others with a window (D27, [firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §4) | VM16.14 | each reaches a login prompt under Odo, and with memory short no page of ordinary memory is found in the window | M |
| VM16.16 | A disk for the firmware's variables, for a guest whose manifest asks for it: at least 1 MiB with `FLUSH`, marked `reserved` in the device tree, with a restricted pool that no other device names, and its registers and pool each in 64 KiB frames of their own ([firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §3.7) | VM16.15 | a variable set in Linux is there after a `SYSTEM_RESET` and after the VM was stopped and started; no other device's backend can reach the pool | M |
| VM16.17 | Desktop: specifications of the `virtio-gpu` commands without 3D, and of `virtio-input`'s configuration and events | VM15 | parsing is total; every command and event has one meaning or a named refusal | M |
| VM16.18 | Desktop: the manifest's screen and seat. Which VMs have a window, each one's name, color and largest size, and which VMs may hear input ([desktop plan](ODO_DESKTOP_PLAN.md) §3) | VM16.17 | each new conjunct of `wellFormed` has a named refusal and a negative manifest; no two VMs share a color and name | M |
| VM16.19 | Desktop: the window core. Where each window is, which is in front, and who draws each pixel | VM16.18 | `pixel_has_one_owner`; `frame_is_ours`: no guest's picture reaches a frame, the bar or another VM's window; bounded by the manifest's number of windows | L |
| VM16.20 | Desktop: the display device core. A guest's pictures, copied from its pool into slots that are its own | VM16.17 | `copy_in_bounds`; the work of one command is bounded by the slot's size; one VM's use of slots is no limit on another's | L |
| VM16.21 | Desktop: the focus core. Which VM hears an event, and the reserved key chord that no VM hears | VM16.18 | `event_reaches_focus_only`, `chord_reaches_nobody`; `focus_change_releases`: a VM that loses the focus sees every held key go up | M |
| VM16.22 | Desktop: the display driver. It asks the firmware once for a frame and holds the frame's memory, and nothing else of the display hardware. It starts by measuring which memory type the kernel gives that memory and what a full redraw costs | VM16.19, X19 | a test picture is on the emulated screen | M |
| VM16.23 | Desktop: the screen service, and the display device's backend | VM16.20, VM16.22 | a stock Linux draws in its window; a test guest that draws outside its picture changes nothing | L |
| VM16.24 | Desktop: the input service, the input devices' backend, and in development builds a source of scripted events | VM16.21 | a stock Linux hears scripted keys | M |
| VM16.25 | Gate: two Linux VMs, each in its window, with a desktop drawn in software | VM16.23, VM16.24 | screen dumps match on `raspi5b`; keys sent to one VM leave no trace in the other | M |

### VM17 — Passthrough and bus-mastering devices (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM17.1 | Manifest and validator: a device's registers and interrupts given to one guest; the D12 rule in `wellFormed`, in the branch VM4.9 decided. A guest is refused every device behind the PCIe function that carries the seat's keyboard (D29) | VM4.9, VM16 | a manifest giving a bus-mastering device to a guest outside the rule is refused | M |
| VM17.2 | The monitor maps device frames into the guest space and binds each interrupt hardware-linked (VM9.7); the device's node is copied into the guest's tree from the manifest | VM17.1 | a guest drives a device that does not master the bus (a UART or an I2C controller) with no exit per interrupt completion | M |
| VM17.3 | Boundary contract: a named DMA contract of the platform (which devices can write which physical ranges), a hypothesis of T6 and never an axiom | VM17.1 | T6's statement names it; the claim index says what would falsify it | M |
| VM17.4 | Native drivers of mastering devices: each computes the addresses it hands its device in a core, as VM16.5 does | VM17.3 | the same theorem shape for each such driver | M |
| VM17.5 | The root complex guard *(only if VM4.9 confirmed confinement)*: a guest's writes to the root complex's window registers are trapped and filtered by a core that accepts only the manifest's window | VM17.3, X4 | `inboundWindow_fixed`: no guest write changes the window | L |
| VM17.6 | The driver domain *(same condition, and only on a machine without a desktop, D29)*: a Linux guest whose RAM is exactly the window owns PCIe2 and RP1, with the message-signalled interrupts routed to it | VM17.5 | the driver domain brings up RP1's Ethernet; a deliberate out-of-window transfer does not land | L |
| VM17.7 | The network uplink: the switch's uplink port served by the driver domain over a declared channel, or, in the other branch of D12 and on a machine with a desktop (D29), by a native RP1 Ethernet driver under VM17.4 | VM17.4 with X20, or VM17.6 | a guest reaches the wire | L |
| VM17.8 | USB: the native driver for RP1's USB controllers, `odo-drive-usb` (X20, never before its 0.1.20, which corrected how a device's slot is given back), as a component under VM17.4, for the devices a desktop needs. The addresses it writes for a controller come from a core. The numbers of the USB 2 ports come from the controller, as checked input, and not from odo-drive's board part. Nothing is left to wait for in odo-drive | VM17.4, X4, X18, X20 | the theorem of VM17.4; a device that is unplugged, or lies about its descriptors, costs only itself | L |
| VM17.9 | USB: hubs, and keyboards and mice in the fixed report format of the USB standard's boot protocol, read by a core. odo-drive has these readers, proved (`report_keeps`, `configuration_keeps`), so this row waits for nothing there | VM17.8 | parsing is total; a report gives at most a fixed number of events | M |
| VM17.10 | Gate: VM16.25's two VMs with a USB keyboard and mouse, and a hostile USB device from an in-tree generator | VM16.25, VM17.9 | **MD** | M |
| VM17.11 | Other USB devices and the 40-pin header through D12's branch *(stretch)* | VM17.10 | registered as debt if deferred | L |
| VM17.12 | Block: an NVMe disk on the external connector (D32), by `odo-drive-nvme` and `odo-drive-bridge`. One component alone holds the registers of the connector's bridge and of the disk, and serves VM16.6 as the SD card's does. By odo-drive's duties C15 and C16 it shuts the bridge's windows before the link comes up, opens them for exactly the driver's memory, and shuts them when the driver is done, when its controller did not stop, and before that memory is used for anything else. If seLe4n's VZ7 has landed by then, the kernel holds the windows and the component asks it for them instead. One slow request ends all that are open on the disk, so a guest can cost the others on it their requests, and VM16.6 has to give those again. The disk interrupts by its pin, because a message would need one more window. If VM4.9 finds that the windows do not hold, the row goes back to the owner, because only a disk that is trusted with all memory could then be used | VM4.9, VM16.6, VM17.4, X18, X20 | `transferAddresses_in_driverRegion` for what the driver asks for and `plan_keeps` for what a hostile disk can reach; on the emulated board, a disk that is sent outside of its windows changes nothing, as VM4.9 saw on the board; a guest reads and writes the disk through VM16.6 | L |
| VM17.13 | Block: USB disks and sticks (D34). The component of VM17.8 serves them to VM16.6. **This is the disk for whoever does not trust it:** it reaches no memory by itself, so it needs neither windows nor an SMMU, and no result of VM4.9. The manifest names the socket and not the disk, because a disk says itself what it is. A disk has a number that is never used again; when it goes, its guests' requests fail, and what comes back is another disk until the owner of the machine says otherwise. The program that serves a disk also hears the keyboards on that controller. RP1 has two controllers, so the seat and the disks can be in two programs. A machine whose RP1 belongs to a driver domain (VM17.6) has no such disk | VM16.6, VM17.8, X18, X20 | `store_keeps`; a guest reads and writes a USB disk through VM16.6; a disk that is pulled out, lies or stalls costs its own guests' requests and nobody's typing | M |
| VM17.14 | A small program that alone holds an Arm SMMUv3, by `odo-drive-smmu` (0.1.19 or later) *(stretch: for a board that has one; the Raspberry Pi 5 has none before PCIe)*. *Proposed on 2026-12-29.* By odo-drive's duty C17 nobody else has the SMMU's registers or the memory for its tables. It shuts the SMMU before any device behind it is at work, lends each device its driver's memory and nothing else, and says when; a device's driver starts only after that and stops before its device is cut off. The memory goes to nobody else before the SMMU has given it back. The board's tables say which device has which number, and the port above each device must check it. The program goes when the kernel takes the SMMU over (seLe4n's VZ8) | VM17.4, X18, X20, and a board | `guard_keeps`; on QEMU's `virt`, an NVMe disk sent outside of its memory changes nothing; on the board, the same | M |

### VM18 — Lifecycle (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM18.1 | The manager and its protocol: start, pause, resume, reset, shut down, destroy, each authorised by a capability naming one VM | VM17 | a manager capability for VM *a* cannot affect VM *b* | M |
| VM18.2 | Pause and resume, by suspending and resuming the VCPUs' threads | VM18.1 | a paused guest's virtual time does not advance | S |
| VM18.3 | The architectural reset state of a VCPU and of each device core, as specifications the cores' reset functions are proved against | VM18.1 | `reset_eq_spec` for each | M |
| VM18.4 | Measured start (T8): the kernel's file is hashed where it lies in the bundle, before it is unpacked or copied (`odo_kernel_loader::load`); the other images are hashed in place in guest memory after loading; each hash is compared with the manifest's, and only then is the VCPU made runnable. The proof discharges T8's two obligations: nothing else can write the kernel's file between hashing and unpacking, nor the kernel in guest memory between unpacking and the first instruction. After any refusal the VM does not start and its memory is scrubbed | VM11.9, VM18.3 | `firstStep_after_measurement`; an image altered in the bundle does not run | M |
| VM18.5 | Reset: stop, scrub, reload, measure, start. The kernel is hashed and unpacked again from the bundle, never kept from the start before | VM18.4 | a guest's `SYSTEM_RESET` returns it to its boot state with no memory surviving | M |
| VM18.6 | Destroy: revoke the VM's untyped subtree | VM18.1 | `destroyedVm_unreachable`, from seLe4n's revocation theorems: no capability to the VM's memory remains, and it is zeroed before reuse | M |
| VM18.7 | Crash containment: a monitor's own fault, or a guest's watchdog, reaches the manager, which applies the manifest's restart policy with a bounded rate and gives each start of a component a number it had in no earlier one (`odo_pool::Life`). The manager's own restart, by the supervisor, is the memory plan's MM6.5 | VM18.5 | killing a monitor affects its VM alone; the restart count is bounded per interval | M |
| VM18.8 | Templates: VMs created at run time from templates and resource pools the manifest declares, with T5 extended by induction over the manager's operations | VM18.6 | `managerPreservesConfinement` | L |
| VM18.9 | Free-page reporting *(stretch)*: pages a guest returns are unmapped and scrubbed | VM18.6 | registered as debt if deferred | L |
| VM18.10 | Gate: a soak of create, run and destroy cycles under QEMU with the kernel's object counts equal before and after; the kill-a-monitor test | VM18.7 | no slot, object or page leaks over the soak | M |

### VM19 — Performance (`Odo`, with kernel rows)

Nothing here is built on a guess. VM19.1 measures, and each later row names
the measurement that justifies it.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM19.1 | The benchmark set and its first profile: exits by kind during boot, idle and load; network and block throughput; interrupt and inter-processor latency; the same workloads on Linux run natively, as the reference. Budgets are set from it | VM18 | a recorded profile and a budget per row of §5.5 | L |
| VM19.2 | Kernel: 1 GiB stage-2 block mappings on VM6.11's model (admissibility, preservation, TLB, non-interference, then dispatch), and the loader's use of them | VM19.1 | stage-2 TLB misses under the memory benchmark fall to budget | L |
| VM19.3 | Kernel: the world switch trimmed to what the profile shows is hot, each trim with its `worldSwitch_restores` proof | VM19.1 | the switch meets its budget; the heap gate still reads 0 | M |
| VM19.4 | Kernel: exit delivery and reply on the composed in-place path end to end | VM19.1 | one exit round trip meets its budget in instructions | M |
| VM19.5 | Packed virtqueues: specification, core, theorem | VM19.1 | `packedWalk_eq_spec`, `packedWalk_bounded` | L |
| VM19.6 | Network offloads between VMs (checksum, segmentation, mergeable buffers) and multiple queues | VM19.5 | throughput meets budget | L |
| VM19.7 | Backends poll while busy, within their own scheduling budget | VM19.1 | notifications per packet under load fall to budget; an idle backend consumes nothing | M |
| VM19.8 | The opt-in mapped backend of D10 | VM19.1 | the manifest flag is honoured and the validator records the widened trust in the VM's row | M |
| VM19.9 | Budgets become gates: instruction-count budgets in CI under rpi5_machine; board numbers recorded beside them | VM19.2–VM19.8 | a change that exceeds a budget fails CI | M |

### VM20 — System proofs and hardening (`Odo`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM20.1 | The backend assumptions T6 needs, each stated as a specification the backend's core is already proved against. The screen and input services are backends here: what one VM sees of another through them is the focus it is given and time, and nothing drawn or typed | VM19 | no assumption of T6 is unproved except the named hardware contracts | M |
| VM20.2 | T6, whole (D21): `subjectIsolation` extended to guest steps, virtual interrupts and shared backends, over VMs created and destroyed at run time (MM6.2) and a shared backend's per-client pools (MM4.4), in one theorem from an accepted manifest to seLe4n's transitions | VM11.11, VM20.1, MM4.4, MM6.3, X9 | `vmIsolation`, no `sorry`, no `axiom`; VM11.11's audit covers it, and the only hypotheses on its list are the manifest's acceptance and the hardware contracts | L |
| VM20.3 | T7: temporal isolation, from `refill_window_bound` and the manifest's admissibility | VM20.1 | `vcpuReceivesBudget` | M |
| VM20.4 | Adversarial campaign: the in-tree generators of VM2.5 and VM15.8 extended to every core and to a whole monitor driven by a hostile guest model, run nightly. *Begun ahead of the kernel in v0.4.11 and v0.4.12*, on the test bench (D31): a hostile guest, one beside it that must not notice, a judge that asks the specifications about every answer and every device, and a nightly run. The debt row *What the judge of the hostile guest does not judge* has what is missing | VM20.1 | each core has run a stated number of cases with the specification as oracle | L |
| VM20.5 | Fault injection: each component of §5.1 is killed and corrupted in turn | VM20.1 | the observed damage is within that component's row of the trust table | M |
| VM20.6 | Speculation review of the exit path and every guest-indexed table, with barriers where a bounds check precedes a guest-controlled index | VM20.1 | each site is listed with its barrier | M |
| VM20.7 | The covert-channel register for Odo: shared backends, the shared cache level, interrupt timing; a mitigation or a manifest control for each, or an accepted-residual entry | VM20.2 | every channel has an owner and a status | M |
| VM20.8 | The `unsafe` census: every block listed with its idiom and argument; the count pinned and derived from the compiler's output | VM20.1 | the census matches the tree | S |
| VM20.9 | The claim index closed: every sentence of the README that claims something links a theorem or a gate | VM20.2, VM20.3 | **M5** | M |

### VM21 — The board and the release (`Odo`, `seLe4n`)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VM21.1 | Bring-up on a Raspberry Pi 5 (*track H*): the kernel at EL2, then one guest on the debug UART, then the screen, the keyboard and the mouse, then a USB disk, then an NVMe disk behind its bridge's windows, then cache maintenance, which no emulator models: the loader's cleaning (VM12.8) and lean-boot's own, with a small disk | VM20 | a guest boots on the board; lean-boot starts from cold and after a restart | M |
| VM21.2 | The board test procedure, scripted, in the manner of seLe4n's hardware testing guide | VM21.1 | one command runs the gate set over the serial console | M |
| VM21.3 | The full gate set on the board; both silicon revisions where available | VM21.2 | **M6**; differences from emulation are fixed or recorded in rpi5_machine | L |
| VM21.4 | Board performance, with the processor's own counters, against VM19's budgets | VM21.3 | the numbers are recorded; a miss reopens the VM19 row that owns the budget | M |
| VM21.5 | Documentation: the user guide, with how a guest encrypts and authenticates its own disk and what that does not find (the threat model's *Encrypted disks*), the manifest reference, the deployment guide and its security checklist | VM21.3 | a new user builds and boots the reference system from the guide alone | M |
| VM21.6 | The release: version 1.0.0, a reproducible build, the list of everything built into the image with its source | VM21.5 | two clean builds produce identical images | M |

## 9. Risks

| Risk | Effect | Answer in this plan |
|------|--------|---------------------|
| The kernel phases wait behind seLe4n's own queue (X1) | VM12 onward stalls | the three tracks of §6: specifications, the runtime, the manifest and the initialiser need no hypervisor support and proceed meanwhile |
| Lean-built cores are too slow on the I/O path (D2) | performance budgets missed | VM2.6 measures on the first core, before any other is written; the hot loops run in the backends, not across the boundary per byte; D2's alternative is kept ready |
| Moving the kernel to EL2 disturbs its proofs more than expected | VM5 grows | the host extensions keep the register names and the one-stage model; VM5 changes no behaviour on an EL1 entry, so every existing gate is its regression test |
| A guest step is hard to state in a model of deterministic transitions | T2 slips | VM8.7 states it as an adapter step under a named contract, the form seLe4n already uses for the platform boundary |
| No SMMU (F5) | passthrough of mastering devices is unsafe or impossible | decided early by VM4.9; both branches of D12 are planned; nothing before VM17 depends on the answer |
| The external connector's bridge does not honour its windows, or no board is at hand to show it (D32) | the first release waits | VM4.9 needs no kernel, so it can run now with odo-drive's board test; a bad result goes to the owner before VM17.12 starts |
| The emulator differs from the board | gates pass and the board fails | VM4 tests the emulator against the architecture first; VM21 runs every gate on the board |
| Composing T6 over shared backends proves harder than its parts | **M5** slips | T5 and T6's native form are closed early (VM11), backends are specified from VM15, and VM20.1 collects the assumptions before the composition starts |
| The desktop makes the first release later | everything that waits for the release waits longer | the rows from VM16.17 are a group beside the others, and **M4** and **M5**'s earlier rows do not need it; the cores of VM16.17 to VM16.21 need no kernel and may be written early (§6) |
| The display or USB needs memory that does not snoop the caches (X18) | the drivers cannot be written on seLe4n as it is | asked of seLe4n now; the scripted input of VM16.24 keeps the desktop's own rows moving |
| Zero dependencies means writing ELF, device-tree, virtio and SHA-256 code in tree | more code to own | each is restricted to what Odo uses and is a proved core; this is the cost D17 chooses knowingly |

## 10. How a row is worked

These apply to every row, in whichever repository it lands.

1. **One row, one pull request, one patch version.** A row that cannot land
   whole is split before it starts, and the rows after it renumbered.
2. **Measure before splitting or building.** An **L** row begins with a
   measurement or a statement of its theorem; if that shows two rows, it is
   two rows.
3. **Proof before live.** A kernel operation is defined and proved in rows
   that do not dispatch it; the row that makes it reachable from user space
   comes after and says which rows covered it.
4. **Specification before core, core before shell.** No shell is written
   against a core whose theorem is not closed.
5. **A gate is tested by breaking the relation it checks.**
6. **Nothing is deferred silently.** A row's unfinished remainder is a row in
   the repository's debt register with an owner and a closure target.
7. **The documentation moves with the code**, in the same pull request, by
   each repository's documentation rules.

## 11. Size of the plan

| Home | Phases | Rows |
|------|--------|------|
| `rpi5_machine` | VM4 | 9 |
| `seLe4n` | VM5–VM9 | 57 |
| `Odo` | VM1–VM3, VM10–VM21 | 151 |
| **Total** | 21 | 217 |

Kernel rows inside Odo-homed phases (VM19.2–VM19.4) land in seLe4n and are
counted with their phase. The memory plan's rows are its own. The counts are those of this revision; a split
changes them, and this table with them.
