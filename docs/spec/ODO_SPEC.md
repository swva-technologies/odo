# Odo specification

**Version:** `0.4.13`

This document states what Odo is and the properties it is built to have.
The Lean modules named here are the authoritative form of each statement;
this text introduces them.

## 1. Role

Odo is a virtual machine monitor that runs as an unprivileged userspace
component of the seLe4n microkernel.  One Odo instance manages one guest.
The kernel owns the hardware virtualization state (stage-2 translation,
vCPU register state, virtual interrupts) and exposes it through capabilities;
Odo holds those capabilities and handles the guest exits the kernel delivers
to it as faults and IPC.

```
 guest (EL1/EL0)      guest (EL1/EL0)
      | exits               | exits
 +----v-----+          +----v-----+
 | Odo  #1  |          | Odo  #2  |      seLe4n userspace, one monitor per VM
 +----+-----+          +----+-----+
      | capabilities only   |
 +----v---------------------v-----+
 |           seLe4n               |      kernel (proved in Lean)
 +--------------------------------+
           Raspberry Pi 5
```

A compromised monitor holds only its own guest's capabilities, so it cannot
reach another guest or the kernel.  Isolation between guests is a kernel
property; Odo's proofs make the monitor *correct*, so that a guest cannot
subvert its own monitor into misusing the authority it holds.

## 2. Components

| Component | Rust | Lean | Status |
|---|---|---|---|
| Typed identifiers, errors | `odo-types` | `Odo.Prelude` | present |
| Component runtime: entry, stop, capability slots, shared memory, event loop, trace | `odo-rt` | none; it decides nothing about a guest | present; no component uses it yet |
| Slot pools | `odo-pool` | Cada's `Cada.Pool.Impl`, `Cada.Pool.Refinement` | proved in Cada and linked; the runtime's capability slots stand on it |
| Guest-physical memory map | — | `Odo.Spec.GuestMem` | specification |
| Guest address map, access resolution and device lookup | `odo-core-memory-map` | `Odo.Spec.MemoryMap`, `Odo.Core.MemoryMap`, `Odo.Refinement.MemoryMap` | proved, linked and measured |
| Generic timer | `odo-core-timer` | `Odo.Spec.Timer`, `Odo.Core.Timer`, `Odo.Refinement.Timer` | proved, linked and measured |
| Power calls (PSCI 1.1, SMCCC 1.1) | `odo-core-power` | `Odo.Spec.Power`, `Odo.Core.Power`, `Odo.Refinement.Power` | proved, linked and measured |
| Placement of a guest's kernel, initial file system and device tree | `odo-core-kernel-image` | `Odo.Spec.KernelImage`, `Odo.Core.KernelImage`, `Odo.Refinement.KernelImage` | proved and linked |
| Loading a guest's kernel, plain or gzip | `odo-kernel-loader`, over Lean-gz's decoder | `Odo.Spec.KernelLoad`, `Odo.Refinement.KernelLoad`, `Odo.Refinement.KernelPeek` | its steps are proved in a Lean form, and replayed; no component calls it yet |
| The guest's board and its device tree | `odo-core-device-tree` | `Odo.Spec.DeviceTree`, `Odo.Spec.Board`, `Odo.Core.DeviceTree`, `Odo.Refinement.DeviceTree` | proved, linked and measured |
| Interrupt distributor (GICv2) | `odo-core-distributor` | `Odo.Spec.Distributor`, `Odo.Core.Distributor`, `Odo.Refinement.Distributor` | proved, linked and measured |
| Interrupt delivery (GICv2) | `odo-core-distributor` | `Odo.Spec.Delivery`, `Odo.Core.Distributor`, `Odo/Delivery/Refinement.lean` | proved, linked and measured |
| A guest's real-time clock | `odo-core-clock` | `Odo.Spec.Clock`, `Odo.Core.Clock`, `Odo.Refinement.Clock` | proved, linked and measured |
| How much of a scarce thing a guest takes | `odo-core-allowance` | `Odo.Spec.Allowance`, `Odo.Core.Allowance`, `Odo.Refinement.Allowance` | proved, linked and measured |
| Trapped system registers | `odo-core-system-register` | `Odo.Spec.SystemRegister`, `Odo.Core.SystemRegister`, `Odo.Refinement.SystemRegister` | proved, linked and measured |
| Exceptions handed to a guest | `odo-core-exception` | `Odo.Spec.Exception`, `Odo.Core.Exception`, `Odo.Refinement.Exception` | proved, linked and measured |
| Virtio transport | `odo-core-virtio-transport` | `Odo.Spec.VirtioTransport`, `Odo.Core.VirtioTransport`, `Odo.Refinement.VirtioTransport` | proved, linked and measured |
| Virtio split queue | `odo-core-virtqueue` | `Odo.Spec.Virtqueue`, `Odo.Core.Virtqueue`, `Odo.Refinement.Virtqueue` | proved, linked and measured |
| Where a guest's sectors are on a disk that several share | `odo-core-extent` | `Odo.Spec.Extent`, `Odo.Core.Extent`, `Odo.Refinement.Extent` | proved, linked and measured |
| The switch between guests | `odo-core-switch` | `Odo.Spec.Switch`, `Odo.Core.Switch`, `Odo.Refinement.Switch` | proved, linked and measured |
| A guest's life: held, let go on, started again, stopped | `odo-core-lifecycle` | `Odo.Spec.Lifecycle`, `Odo.Core.Lifecycle`, `Odo.Refinement.Lifecycle` | proved, linked and measured |
| A guest's watchdog | `odo-core-watchdog` | `Odo.Spec.Watchdog`, `Odo.Core.Watchdog`, `Odo.Refinement.Watchdog` | proved, linked and measured |
| Sockets between guests | `odo-core-socket` | `Odo.Spec.Socket`, `Odo.Core.Socket`, `Odo.Refinement.Socket` | proved, linked and measured |
| Virtio device formats | `odo-core-virtio-device` | `Odo.Spec.VirtioDevice`, `Odo.Core.VirtioDevice`, `Odo.Refinement.VirtioDevice` | proved, linked and measured |
| A guest's screen device | `odo-core-display` | `Odo.Spec.Display`, `Odo.Core.Display`, `Odo.Refinement.Display` | proved, linked and measured |
| Windows on the screen | `odo-core-windows` | `Odo.Spec.Windows`, `Odo.Core.Windows`, `Odo.Refinement.Windows` | proved, linked and measured |
| Who hears the keyboard | `odo-core-focus` | `Odo.Spec.Focus`, `Odo.Core.Focus`, `Odo.Refinement.Focus` | proved, linked and measured |
| A guest's keyboard and pointer | `odo-core-virtio-input` | `Odo.Spec.VirtioInput`, `Odo.Core.VirtioInput`, `Odo.Refinement.VirtioInput` | proved, linked and measured |
| One terminal for many guests | `odo-core-multiplexer` | `Odo.Spec.Multiplexer`, `Odo.Core.Multiplexer`, `Odo.Refinement.Multiplexer` | proved, linked and measured |
| Screen commands | — | `Odo.Spec.VirtioGpu` | specified; `odo-core-display` reads them |
| What serves a guest's devices | `odo-disk`, `odo-network`, `odo-screen`, `odo-input` | none; they ask the cores above | on the test bench (D31); not on seLe4n |
| What serves a guest's console and gives it random bytes | `odo-terminal`, `odo-entropy` | none; they ask the cores above | on the test bench (D31); not on seLe4n |
| What Odo says at the terminal that guests share | `odo-console` | none; it asks the core of the terminal | on the test bench (D31); not on seLe4n |
| What draws the windows and the bar, and what chooses the window that hears | `odo-compositor`, `odo-seat` | none; they ask the cores of the windows and the focus | on the test bench (D31); not on seLe4n |
| What carries the packets of guests' sockets | `odo-socket` | none; it asks the core of the sockets | on the test bench (D31); not on seLe4n |
| What keeps the frames that wait for a guest | `odo-switch` | none; it asks the core of the switch | on the test bench (D31); not on seLe4n |
| Exit decoder | `odo-core-decode` | `Odo.Spec.Exit`, `Odo.Spec.Decode`, `Odo.Core.Decode`, `Odo.Refinement.Exit`, `Odo.Refinement.Decode` | proved, linked and measured |
| Program file (ELF) reader | `odo-core-elf` | `Odo.Spec.Elf`, `Odo.Core.Elf`, `Odo.Refinement.Elf` | proved and linked |
| Boot bundle index | `odo-core-bundle`; written by `scripts/make_bundle.py` | `Odo.Spec.Bundle`, `Odo.Core.Bundle`, `Odo.Refinement.Bundle` | proved and linked |
| Messages between Odo's programs | `odo-core-message` | `Odo.Spec.Message`, `Odo.Core.Message`, `Odo.Refinement.Message`, `Odo/System/Delivery/` | proved and linked |
| Manifest validator | `odo-core-manifest`; written by `scripts/make_manifest.py` | `Odo.Spec.Manifest`, `Odo.Core.Manifest`, `Odo.Refinement.Manifest`, `Odo/System/Manifest/` | proved and linked |
| Memory grants | — | `Odo.Spec.Grant`, `Odo.Refinement.Grant`, `Odo/System/Grant/` | specified and proved, over Cada's block tree; no code yet |
| SHA-256 | Lean-sha256's `lean-sha256` (D33) | `LeanSha256.Spec`, `LeanSha256.Core`, `LeanSha256.Refinement` | proved and linked |
| Values a guest chose | `odo-untrusted` | — | present |
| VM authority on seLe4n | — | `Odo.System` | shape only |
| Development console | `odo-core-console` | `Odo.Spec.Console`, `Odo.Core.Console`, `Odo.Refinement.Console` | proved, linked and measured |
| Monitor | `odo-monitor` | none; it asks the cores above | runs a guest with one to four processors, a disk, a network device, a screen, a keyboard and a pointer, and interrupts from its timers, its devices and its processors, on the test bench (D31); not on seLe4n |

Every component that decides on guest-controlled input is a **proved core**,
written in Lean and linked into the Rust components: a specification, the core
itself, a proof that it meets the specification and a thin safe Rust face
(`rust/odo-core-*`).  A component's Lean is a directory under `Odo/` with the files
`Spec`, `Impl`, `Refinement` and `Theorems`.  What needs seLe4n's model is under
`Odo/System/`.  The table names Lean namespaces, and a file or directory where the
namespace does not tell.  Namespaces are split by role: what `Odo/Timer/Impl.lean`
declares is in `Odo.Core.Timer`.

The virtual GIC's list registers and the device backends are planned as further
proved cores; the schedule is the WS-VM plan in `docs/planning/`.

## 3. Guest-physical memory map

A guest's RAM is a list of regions `[base, base + size)` in intermediate
physical address space, each non-empty, aligned to 4 KiB and ending below
2^64 (`Region.mk?`, which checks emptiness, then alignment, then overflow).
Addresses are typed (`Ipa`), as in Rust, and lengths are 64-bit words.
Regions are pairwise disjoint (`Disjoint`), so an address lies in at most one
(`Disjoint.address_unique`); `insert` appends a region only if
it overlaps none present, and `insert_preserves_disjoint` proves the
invariant is kept.

`Odo.Spec.MemoryMap` gives each region a use (RAM, read-only memory, or an
emulated device's registers) and resolves an access or a guest-named buffer to
the one region that holds all of it.  `resolve_in_bounds` and
`resolveRam_in_bounds` state what an accepted one satisfies.

The core works on a table sorted by address, of a capacity fixed when the
monitor is built.  `append` adds a region above the last one and refuses any
other, so a table it built is `Ordered`, which implies the invariant.  The
caller holds the table, and the core decides each step of a search by halves,
then asks its question of the one region that can hold the address.
`access_eq_spec` and `buffer_eq_spec` prove that this answers as `resolve` and
`resolveRam` do.  An emulated device is found by the same search: its registers
are a region whose use names it.  Finding one among 16 costs 170 instructions
on the emulated Cortex-A76 (budget 192).

## 4. Proved cores

**The decoder.**  `Odo.Spec.Decode.decode` says what a syndrome register means
when a guest takes a data abort: the access the instruction made (width, sign
extension, register, ordering) when the syndrome describes it, its direction,
and why it faulted.  It is stated field by field against the Arm manual.
`Odo.Core.Decode.decode` is the code that runs, and `decode_eq_spec` proves the
two agree on all 2^64 inputs.  The core's second function, `exit`, says for
every exit what kind it was, who answers it and how far to move the program
counter (`exit_eq_spec`).  Reading a data abort through both costs 154
instructions (budget 160).

**How a core is linked.**  A core takes and returns machine words.  Its crate's
build script has Lake compile the Lean module to C, compiles that with the C
compiler in Lean's own toolchain, and links the result alone.  That link fails
if the core refers to anything outside itself, so a core cannot reach Lean's
allocator, and it fails if the core reads a constant that only Lean's module
initialiser would set.  The Rust declaration and a C assertion on the function
are made from one signature.  The declared functions are private to the core's
Rust face, so other code gets the face's types and checks.

**Around a core.**  Where a face loops over a table or makes several calls, the
proof covers a Lean form of those steps.  The specification's answers about
whole inputs (program files, bundles, manifests, messages to hash, memory maps,
guests making power calls, kernel placements, guests using their interrupt
distributor) are replayed through the face
itself, on the host and on the target.

**What a call costs.**  On an emulated Cortex-A76 with exact instruction
counting, a call to the linked decoder, with its answer unpacked, takes 44.0
instructions, against 34.8 for the same decoder written directly in Rust.  The
budget is 16 instructions over the direct form, and Tier 3 fails above it.

**Untrusted values.**  What a guest or another domain chose has the type
`Untrusted<T>`.  It has no comparison, arithmetic, conversion or formatting,
and only a core's Rust face can take its content out.

## 5. Guest architecture

**Exits.**  `Odo.Spec.Exit` maps each of the 64 exception classes to an exit
kind, under the trap configuration the kernel fixes for guests, and says who
answers it and how far the program counter moves.  A guest kernel's own `BRK`
goes straight to that kernel (D22).  Only a VM whose manifest says it is
debugged from outside has its debug exceptions routed to its monitor
(`MDCR_EL2.TDE`), which must hand back those its debugger did not plant.

**Exceptions handed to a guest.**  An exit the monitor does not answer becomes
an exception the guest's own kernel sees as if the processor had raised it.
`Odo.Spec.Exception` states what that leaves in the program counter, the
status, `ESR_EL1` and `FAR_EL1`, for an undefined instruction, a refused memory
access and a debug exception handed back.  A refused access is a synchronous
external abort, which is what a board's bus answers where nothing is.  The core
computes all but the values that only move, and `vector_eq_spec`,
`status_eq_spec` and `syndrome_eq_spec` cover every input.  The syndrome of a
refused access costs 24 instructions.  Every exception is synchronous: an
interrupt reaches a guest through the virtual interrupt interface.

**The monitor.**  `odo-monitor` turns each exit into a reply: put this value in the
register the exit names and step over the instruction, return from a call, hold the processor, give the guest an exception, or end the guest.
It decodes the exit, finds the device, and asks the core whose matter it is.  It reads the processor through a
trait that offers what decision D8's message will carry, so it knows no kernel.  Where nothing
is, the guest takes an external abort or stops, by its configuration.  A guest that uses `SMC` finds it undefined.  Until
seLe4n runs guests, `odo-bench` takes its place under QEMU and `odo-bench-guest` checks what a guest sees.  Ubuntu 24.04's unmodified kernel starts there too, with
four processors, reads and writes a disk, draws on a screen and hears a keyboard and a pointer.  Two of them also run side by side,
each with two processors, a disk and a window of its own.  The whole distribution starts from its own disk, through lean-boot, and so do Debian 13 and Fedora 45.  A test logs in
at the guest's console, asks for random numbers (Ubuntu and Debian) and the time, and switches the guest off.

A guest has one to four processors, and each may run while the monitor works for another.  The monitor takes one call at
a time, about the processor that the call names.  Turning a processor on or off is a power call: the monitor says where it is to
begin, and the kernel starts it.

**The development console.**  A guest can have a UART of the type `arm,pl011` at `0x09000000` that only
transmits, takes every byte at once and never raises its interrupt.  Its device tree node says where it is.  `read_eq_spec` and `write_eq_spec`
cover every offset and value.  What a load of any width and sign leaves in the guest's register is `loaded_eq_spec`'s.

**Time.**  `Odo.Spec.Timer` describes one timer of a virtual CPU.  Its deadline
is a number of ticks from now, so it stays right when the counter wraps.
The virtual timer is hardware; the core emulates the physical one.  After any run of
writes, `timer_eq_spec` states that it answers every register, the interrupt line and
the deadline as the specification does, and `deadline_correct` that its line is up at
the deadline and at no tick before.  A read takes 14 instructions.  Setting the
deadline is the kernel's part.

**Power.**  `Odo.Spec.Power` is the state machine behind `CPU_ON`, `CPU_OFF`,
`CPU_SUSPEND` and the system calls.  A suspend request is a wait for an
interrupt; optional functions answer "not supported".  The core holds the
states of up to 32 processors in one word, and `step_eq_spec` proves its
outcome and the states after it for every call in every state.

**A guest's life.**  `Odo.Spec.Lifecycle` says what happens to a guest as a whole: it runs, is held, waits to be started
again, is being put in its memory, or is stopped.  The guest that ends by itself switched off, asked for a restart, hung or broke.
`step` is total, and says for each event what is to be done.

A guest that is held counts no further (`paused_count`), and nothing that happens to one in the middle of its life moves its
count (`count_step`): letting it go on moves its origin by as long as it was held.  So its timers are late by nothing, and to its
programs no time went by.  Its wall clock, which counts the host's seconds, goes on.

A guest is started again after it ends only if its manifest says `restart = true`, and never after it switched itself off.  Each such start takes
a unit of an allowance (`Odo.Spec.Allowance`), so a guest that ends at once every time cannot keep the machine busy: its
own starts between two moments cost at most the ticks between them and one burst (`restarts_bounded`).  One that has to wait is started
once there is a unit (`due_starts`).  What its manager starts takes none.  Each start has a number that none before had (`starts_run`).
`step_eq_spec` states that the core does what `step` does while the system's count is below 2^63.  An answer takes 19 instructions.

**A guest's watchdog.**  A guest that hangs cannot say so.  Every guest has a watchdog that is off until the guest switches it on; then it
has to pet it every so often.  It is Arm's generic watchdog, `arm,sbsa-gwdt`, which stock kernels know, with its interrupt at INTID 41.
`Odo.Spec.Watchdog` says that one that is petted in time says nothing (`petted_quiet`), and that one that is not warns
the guest with its interrupt as soon as the time is over, and has the guest taken for hung after as much time again (`unpetted`).  That is an end like
any other, so the manifest says whether the guest is started again.  A guest that hung cannot save itself any more.

It counts what the guest counts, so holding a guest does not make it hang.  It does not matter how often the monitor looks
(`pass_pass`), and the core says when it has to (`quiet_correct`), so a watchdog costs no turn of its own until its time is over.  The refinement theorems hold while the guest counts
less than 2^63.  Two of the core's functions together, the time that passes, take 20 instructions.

On the test bench a restart stops the guest's processors, has its devices let go of its memory, clears and loads that anew from the bundle, and makes the
monitor's state for it from nothing.  A small guest finds there that nothing it wrote before is left, in memory, in
its timer or in its interrupt controller, and a Linux guest is started again while the one beside it runs on.  There is no manager yet:
the bench itself holds each guest for a while now and then.  How often a guest may be started again is a constant of the bench.

**Booting a kernel.**  `Odo.Spec.KernelImage` places an arm64 `Image`, its
initial file system and its device tree in one region of guest RAM, as Linux's
boot protocol asks.  `place_good` states that every layout keeps the three
apart, inside the region and aligned as the protocol wants, and
`layout_eq_spec` that the core gives that layout or the specification's reason
to refuse.  A kernel whose header does not say how much memory it needs is
refused.

**Loading a kernel.**  `Odo.Spec.KernelLoad` takes the kernel's file as the bundle
holds it, an arm64 `Image` or one inside a gzip member, which an arm64 kernel cannot
unpack itself (D23).  The file is hashed first, and nothing is read from one whose
hash is not the manifest's.  A gzip kernel's first 64 bytes are unpacked into a work
area and say where the kernel goes; it is unpacked there, straight into guest RAM,
with the region's end as the limit, and all three images are placed again by the
header and the length that are now in RAM.  A file with bytes after its gzip member
is refused.  `right_bytes`, `confined`, `frame` and `bounded` in
`Odo.Refinement.KernelLoad` state what an accepted file leaves in RAM, what any file
may change, and how much work it may cost.  They are about a Lean form of the steps,
which applies Lean-gz's, SHA-256's and placement's own theorems.  That the Rust
makes the same steps in the same order is by review and by replay of 229 whole files.

The first 64 bytes need 65,600 bytes of room, because the decoder writes a match or a
stored block whole or not at all.  `peek_agrees` proves that no kernel is refused for
want of it.  With the decoder's own 25,024 bytes that makes the work area 90,624
bytes, which the caller gives.  After a refusal guest RAM may hold part of a kernel,
so the guest must not start and its memory must be scrubbed.

**Guest firmware.**  To boot a distribution's own disk image a guest starts with
lean-boot, a UEFI firmware (D24).  Its image has a kernel's header, and Odo loads
and measures it as a kernel.  It is guest code: the monitor does nothing for it that
it does not do for any guest, and nothing Odo proves rests on it.
`firmware/lean-boot.json` pins its commit and its hash.  On the test bench it boots Ubuntu 24.04, Debian 13 and
Fedora 45, each from the distribution's own disk image, and a test logs in to them.

**The guest's board.**  `Odo.Spec.Board` is the board every guest runs on (D15):
RAM from 1 GiB, one to eight processors, power calls, a GICv2 at `0x08000000` with
the processor's own half at `0x08010000`, the generic timer, a real-time clock at `0x09010000`, a watchdog at `0x09020000` and, if the guest is to have them, the development console, a disk, a network device, a screen, a keyboard and a pointer, a
console that it is typed to at, a source of random numbers, sockets to other guests, and a disk for its firmware's variables.  The guest learns of it
from a device tree, and `Odo.Spec.DeviceTree` is that tree's binary format.
`read_write` states that a reader of the format gets back any tree that was
written, and the memory that it reserves.  The core gives the tree one word at a time and keeps nothing between
two, at 262 instructions for a word of the strings; `words_eq` proves the words to
be the specification's for every guest.  A tree has at most 6636 bytes.  The names of all properties that any guest's tree
has are in every tree, so each is at one place whichever devices the guest has.  Whether
Linux understands what the tree says is not a theorem: its own bindings check
twelve trees in Tier 3.  They do not know that a virtio device can name a pool or the bus that it reaches memory by, though Linux reads both on any
device, and the check allows those messages.  Other virtio devices join the tree with the code that emulates them.

A guest with the development console is told in `chosen` that it is where to write (`stdout-path`), and the console names a clock,
because Linux does not use a PL011 without one.

A disk's pool is the first 8 MiB of RAM, and the tree has the guest's kernel keep it for the disk's driver.  The 2 MiB from
`0x40800000` on are the network device's, those from `0x40a00000` on the console's that it is typed to at, and those from
`0x40c00000` on are for random numbers, those from `0x40e00000` on for sockets, and those from `0x41000000` on
for the firmware's variables.  A guest with a
window has a pool from `0x41200000` on, which its screen, its keyboard and its pointer share.  Its size is
the board's to give, a multiple of 2 MiB up to 1 GiB, because it must hold every picture whole.  No
initial file system lies in a pool (`Guest.Valid`), and the monitor places the kernel and the tree past them too.

The kernels of Debian 13 and Fedora 45 do not know such pools.  A guest of theirs gets one **common pool** instead (D27): the first
bytes of its RAM, or those after the 2 MiB for its firmware's variables, whole pages up to 1 GiB.  The tree then says that the disk, the network device, the console, the source of random numbers and the sockets reach memory by a bus of their own
whose `dma-ranges` is that pool, so the kernel puts their queues there and copies what lies elsewhere.  It reserves the pool,
so that lean-boot loads nothing there; Linux started by it drops that reservation.  And it asks Linux to keep its area for
large buffers beyond it.  The transport confines the devices to the common pool as it does to a pool of their own.
A common pool is for a guest that starts with firmware, and such a guest has no window.

**A disk for the firmware's variables.**  lean-boot keeps UEFI variables, such as what to boot next, on a virtio disk that only it
uses.  A machine has one if its manifest gives it sectors for that (`variables = [...]`), at least 1 MiB of them.  Its node comes last and
says `status = "reserved"`, so an operating system leaves it alone.  Its pool of 2 MiB is its own
in every guest, also in one with a common pool (`variables_there`, `common_there`), because the firmware uses it while the operating system runs and
owns all the others.  Its registers, at `0x0a010000`, and its pool lie in 64 KiB frames that nothing else shares.  To the
monitor and to what serves it, it is a disk like the other.  Nothing in Odo reads what is on it.

**Interrupts.**  `Odo.Spec.Distributor` is the GICv2 distributor's register
machine.  The code keeps 32 interrupts to a bank of 13 words, because a guest
reads and writes most of their state 32 at a time: an access changes one word,
and a write that changes four interrupts takes at most 54 instructions.  Each processor
has a bank of its own and shares the others, in an array fixed at start.
`distributor_eq_spec` states that after any run of writes, interrupts raised,
acknowledgements and deactivations, that memory stands for the specification's
distributor, and every read of every register answers as it does.

`Odo.Spec.Delivery` says which interrupt a processor is offered next
and which unacknowledged offer is taken back.  The code finds what may be offered
32 interrupts at a time and compares them as one number each, the priority and then
the interrupt.  `delivery_eq_spec` states that after any run, and whatever the
processor holds, it offers and takes back what the specification does;
`lowered_is_withdrawn`, that a level-sensitive interrupt whose line drops before it
is acknowledged is taken back.  Choosing takes 458 instructions for a guest with 256
interrupts, two of them waiting.  Putting an offer in a list register, and the CPU
interface that shows it to the guest, are the kernel's and the hardware's.

The monitor holds up to four offers for a processor, as many as a GIC-400 has list registers.  Each time
the guest is about to run or to wait, `Machine::settle` first learns what the guest has done with them, then
sets the lines of the two timers, takes back the offers that no longer stand, and offers what is most
urgent.  An urgent interrupt that finds no room takes the place of the least urgent one the
guest has not acknowledged.  The kernel gives the monitor a turn whenever the guest is done with an interrupt, because a
line that is still up interrupts again, and at the emulated timer's deadline.

What the monitor knows of a processor that runs is as old as that processor's last turn.  So an interrupt that one
processor sends another waits beside those already pending, and its processor receives it at its next turn, once the monitor has learned
what it acknowledged.  `send_received` states that it is pending then, whatever was acknowledged in between.  A shared
interrupt that a processor holds is offered to no other until that one gives it back, also if the guest has directed it
elsewhere.  After each turn of one processor the kernel asks `Machine::is_due` about the others, and makes those leave the guest that
are to have or to lose an offer.

**System registers.**  `Odo.Spec.SystemRegister` lists every encoding that has
an answer; the rest are undefined.  An identification register shows only
listed fields, so a feature nobody decided about is hidden.  A guest sees no
AArch32, no performance monitors and the fewest debug registers.  Classifying a
trapped access no rule covers, which makes every comparison, costs 60
instructions.  `classify_eq_spec` and `view_eq_spec` cover every syndrome and
every value the hardware may hold.

**Virtio.**  `Odo.Spec.VirtioTransport` is the modern virtio-mmio register
window: a driver brings a device up one step at a time, and a queue is enabled
only if its three areas are in the memory the device can reach.  A device is confined to one
pool of the guest's RAM, unless its manifest gives that up: it then offers and requires
`VIRTIO_F_ACCESS_PLATFORM`, and the Rust face keeps the pool, so that no caller can have its
queues checked against more (`confined_in_pool`).  A reset of a running device shows as
finished only once the device has let go of its queues.  Until then the status register
reads as `DEVICE_NEEDS_RESET`, and `zero_after_run` proves that where it reads 0 the device
holds none.  The same goes for one queue and `QueueReady` (`off_is_let_go`).  The core keeps a device in four words and four for
each queue, and asks the guest's memory map about each area.  `transport_eq_spec` states
that after any run of a driver's writes and the device's own events, every effect, every
register, the interrupt line and every queue are the specification's, and
`enabled_is_valid` that a queue the core calls enabled is one the device can use.  A read
takes at most 33 instructions.

`Odo.Spec.Virtqueue` walks a descriptor chain over memory the guest may rewrite between
any two reads.  The core never reads that memory: the Rust face reads each word once and
passes it in, so what is checked is what is used.  A walk keeps one bit for each entry it
has met.  `walk_eq_spec` and `take_eq_spec` state that whatever each read returned, the
chain taken or the reason it was refused is the specification's, and `walk_bounded` that a
walk reads no more descriptors than the queue has.  Checking a descriptor takes at
most 29 instructions with the call, besides the search for its buffer.  A chain keeps its head until it is given
back, so a device cannot give one back twice.

Each side names the index it waits for (`VIRTIO_F_EVENT_IDX`), so that neither is told of
every chain.  After a batch, `signal` answers whether the driver is due an interrupt:
exactly when the chain it named is among those given back since the last answer
(`signal_iff`, `signal_eq_spec`).  Before it sleeps, a device calls `listen`, which names
the next chain and then looks once more whether one waits; `listen_hears` states that a
driver which follows the standard then tells it of the next.

`Odo.Spec.VirtioDevice` gives the configuration spaces and request headers of
the console, block, network, entropy and socket devices.

**A disk.**  `blockAction` says what a disk does with a request, from the header and from how many bytes
it may read and write; how the driver splits them over buffers means nothing.  A request for a sector
that the disk does not have fails, and one with no room for a header or a status shows a broken driver
(`block_eq_spec`, `action_in_capacity`).  So does one for more than 62 buffers of 64 KiB, which is what the disk
tells its driver (`action_limited`): the buffers of a request may all be the same memory, so the size of a
guest's pool limits nothing.  `odo-disk` takes requests from the queue and does them on a
store.  It reads each byte once, allocates nothing, and does a limited number at a time, and none after it
moved as much as the longest request.  A turn thus moves less than 8 MiB.

The monitor answers the registers of all these devices, from `0x0a000000` on and 4 KiB apart,
from the proved transport, each confined to its pool,
and their configurations from the devices' cores.  The trait `odo_monitor::Backends` is what it tells the one that serves a device: here
are its queues, there are requests, let go.  A write that resets a device returns only when it has let go.  On Odo components will serve the devices.

**A disk that several share.**  A machine's disk is one or more extents of a real disk, one after another (`Odo.Spec.Extent.locate`).
The disk for its firmware's variables is made of extents too, and an extent says which of the two it belongs to; no sector is in both (`own_apart`).
What serves the disk asks the core for the place of each sector and touches no other: `odo_disk::Part` is a store of one guest's
extents alone.  No request of a guest reaches a sector outside its own extents (`clientSector_in_extent`).  Whatever a guest writes, every other
guest, and its own other disk, reads what it did before (`others_keep`), and the guest itself reads what it wrote (`read_write`).
An extent can be only read.  Several machines may have it, a system that they all start from, and it is stored once.  The core gives
no place for a write there, so the request fails.

A machine that is to write to such a system has `changes`: as many sectors of its own on the same disk.  What it writes to a sector of the system goes to the
one with the same number there, and `odo_core_extent::Changes` keeps a bit in memory that says so.  The machine reads what it wrote, and the system
everywhere else.  Whoever starts it clears the bits, so it then finds the system as it was at first, whatever it did in its earlier lives
(`start_fresh`).  Nothing is lost that should be kept if the bits are lost too: that is a new start.  What is to last goes to an extent that is
written.  Whatever all machines of a disk do, the system holds what it did (`shared_keeps`).  The changes take as much of the disk as the system does.
In return no write has to look for room or can find none, and there is no table on the disk that could be damaged.

On the test bench two Linux guests have two extents each of one disk of 10 MiB in memory and start from a third together.  They check from the inside
that theirs hold what they came with and then what was written.  One can only read the third.  The other changes it, reads its changes, crashes, and
finds the third as it was, but its own two as it left them.  Ubuntu starts from its image, which is the same afterwards, bit for bit: a file that
it wrote is gone after a restart, and the UEFI variable that it set is there, because the disk for its variables is written.

**A network.**  `Odo.Spec.Switch` is the switch between the machines.  Each has a port, with one address that Odo chose, and
the ports from which frames may flow to which are fixed too.  `ofManifest` takes both from the manifest: a port for each machine
that has a network device, and the flows that its domain declares.  A well-formed manifest gives no two of them one address
(`ofManifest_valid`).
The switch learns nothing from what it carries, so it has no table that a machine could fill, and what one machine sends never
changes where another's frames go.  A frame goes out only at ports that frames may flow to from where it came in, and never back
(`forward_respects_flows`, `forward_respects_labels`); only if it gives the sending port's address as its own
(`source_is_the_senders`); and to the one port that has its destination, or to all of them if that is a group
(`only_the_addressee`, `reaches`).  A frame that finds no room at a port is lost, and **the sender is not told**, because an answer
would be a way back where only one direction is permitted.  So what waits at a port after any run is what would wait there had nobody sent
but those who may (`heard_from_flows_only`), and it is never more than its room (`waiting_bounded`).  The core
answers for one port at a time (`delivers_correct`).

The network device offers its address, that the link is up, and packets of up to 1500 bytes, and no work done for the driver.  A chain
that leaves work to do, has room to write or no whole header shows a broken driver, and what is no frame by its length is dropped
(`network_eq_spec`, `sent_in_buffers`).  `odo-network` copies a frame out of the guest's memory once, and the switch decides about that
copy.  `odo-switch` keeps a limited number of frames for each machine.  Neither allocates.  There is no way to the outside yet
(VM17.7).

**Sockets.**  Two guests can open streams to each other as programs on one machine do, with no network addresses to set up.  The manifest
gives a machine sockets (`sockets = true`), and `Odo.Spec.Socket.reachOf` says who reaches whom: both must have them, and
information must be declared to flow both ways between their domains, because each end of a stream tells the other what it
has taken.  So sockets add no flow that the labels forbid (`reach_respects_labels`).  Others name a machine by its place in the
manifest and 3, since the standard keeps the numbers below that; no two have the same (`address_injective`).

The core looks at each packet's header (`judge_eq_spec`).  It passes one on only to a machine that the sender reaches
(`delivered_respects_reach`), and only if it gives the sender's own number (`source_is_the_senders`).  A packet to any other machine is
answered with a reset, so such a connection is refused at once (`refused_at_once`), and no reset is answered with
another (`reset_unanswered`).  There is nothing at number 2, which stands for the host: Odo offers a guest no service there.

`odo-socket` keeps no data.  It moves a packet from the sender's buffers to the receiver's in as many pieces as those need, and the
receiver gets all of it in order (`carry_whole`).  So nothing is lost, and Odo needs no memory for what is under way.  The price is that a
sender waits for a receiver that gives no buffers, with everything that it sends to others.  It does not wait without end: a receiver
that has given none for a certain time, while a packet waited, is taken for one that is not there until it gives one.  What is
sent to it meanwhile is answered with a reset, at once.  So a guest that is held, or hangs, costs those that send to it their connections
to it, and that time once.  It is not told: its own end of a connection stays open until it sends something, which its peer answers with a
reset.  How long the time is, is for whoever starts the relay to say; the test bench gives 5 seconds.

**A console, a clock and random numbers** are served on the test bench only.  Every guest has the clock.  The manifest says which guests have
a console that they are typed to at (`terminal = true`) and which get random numbers (`entropy = true`).

The console's device carries bytes both ways and looks at none of them.  `odo-terminal` takes at most 4096 bytes from one chain, and what is typed
waits until the guest gives it room.  It has 24 lines of 80 characters.  `chosen` does not name it yet (G5 of the guest firmware plan).

**One terminal** serves all guests that have a console, up to nine, and Odo itself (`Odo.Spec.Multiplexer`).  Each has a stream of text of its own.
A row of the terminal begins with the digit of the stream that wrote it, `0| ` for Odo and `1| ` for the first guest, and holds at most 76
characters of it; a longer row goes on in the next, which begins with `1+ `.  What a guest writes is hostile.  Only printable ASCII and the ends of rows
leave, whatever it writes (`sent_safe`): an escape sequence is taken out whole, a tab is a space, and a character
beyond ASCII is a `?`.  So a guest gives the terminal no order, and each row says truly whose it is (`sent_rows`).  A guest can still write
`0| ` in its row, after its own digit.

At first Odo hears what is typed, and a digit chooses a guest.  That guest hears every byte after it and nobody else does (`typed_reaches_chosen_only`), but
for Control and `]`, which bring the person back to Odo and which no guest hears (`back_reaches_nobody`).  Nothing that a guest writes changes who hears what
(`heard_whatever_is_written`).  While a guest is chosen, the terminal shows its text as it comes, and Odo's own rows above that.  The others' rows are not shown
(`others_are_silent`), so none can flood the one in use; `odo-console` counts them and says how many there were.  While none is chosen, each stream's rows are shown once they are
whole.  What is typed for a guest that takes nothing waits up to 4096 bytes on the test bench, and what comes after is lost: a guest must not
keep a person from leaving it.

The clock is a PL031 without an alarm (`Odo.Spec.Clock`).  What it keeps is how far its guest is ahead of the host, so a guest that
sets its clock changes nobody else's, and the clock goes on from what was set (`read_after_set`).  It counts 32 bits of seconds, which
end in the year 2106.

On the test bench the host makes the random bytes.  On a board no guest will get the hardware's own words, but those of a generator that is
seeded from more than one source (VM16.4).  What makes them can be slow and serves all guests, so `odo-entropy` gives each guest no more than its allowance
(`Odo.Spec.Allowance`): one byte every so many ticks, and a limited number at once.  Whatever a guest asks for, and however often it
starts its device again, what it gets between two moments costs at most the ticks between them and one burst (`run_bounded`).  If all the
allowances together are no more than the hardware makes, no guest can take another's.  A guest that had its share is served again
after exactly as long as it takes for there to be a byte (`delay_correct`).  A byte is given once and then forgotten.  A guest gets its buffer back when that is full, however long it takes: a
device may give it back sooner, but some drivers then stop (Ubuntu 24.04's at 6.8.0-151).

A guest that starts with lean-boot has random numbers from its first instruction on.  Linux then puts itself at a random address
(KASLR) and, on a Cortex-A76, separates the kernel's page tables from those of programs (KPTI).  That makes the guest safer against its own programs, and slower: on
the emulator, Ubuntu 24.04 needed 99 seconds instead of 65 to the same point of its start (one run each, the second with `kpti=off`).  What it
costs on a Raspberry Pi 5 is not measured.

**A screen, a keyboard and a pointer** are served on the test bench only.  `Odo.Spec.VirtioGpu` has the commands of
`virtio-gpu` without 3D, for one screen and pictures of four bytes a pixel.  `parse` gives the one command that some bytes
stand for, or one of the standard's errors (`parse_bytes`, `parse_valid`, `refusal_is_an_error`).

`Odo.Spec.Display` is what the device does with a command.  Each machine has a device of its own, with a number of
slots of one size, and each picture that the guest makes takes one until the guest forgets it.  The guest attaches
pieces of its memory to a picture, which the machine's address map has resolved, and asks for a part of the picture to
be copied from them.  What the screen shows is the slot, so a later change to the guest's memory changes nothing that is
shown.  Whatever the guest asks for, each byte that is copied comes from a piece that it attached to a picture and goes
to that picture's bytes in the picture's own slot (`copy_in_bounds`), and all of a part is copied or none
(`length_moves`).  The core finds the bytes run by run, with at most one round for each line of the part and each piece
(`copy_correct`, `copy_rounds`), and whole lines are one run.  Only a machine's own pictures keep it from making another
that fits (`create_iff`).  `odo-screen` takes the requests from the device's two queues, reads each byte of them once, resolves
each piece of memory with the map's core, and does a limited number at a time.

`Odo.Spec.VirtioInput` has the two input devices.  A
pointer says where it is, not how far it moved, because the desktop knows which window it is in.  A device says only
what it told its driver that it has (`said_is_announced`).  Neither has lights, so what a guest sends to its keyboard means nothing.  The linked core
gives a device's configuration for whatever the driver asks, and writes no event that the device may not say (`space_words`,
`question_correct`, `event_correct`).  `odo-input` keeps a limited number of events for a guest that does not take them, and
drops what comes after; when there is room it says where the pointer is and which keys went down or up in the meantime.

`Odo.Spec.Focus` says who hears them.  One listener has the focus, a machine or Odo itself, and is told every event; nobody else
is told anything (`event_reaches_focus_only`).  Control, Alt and Escape, with Escape last, give the focus back to Odo.  No
machine hears that Escape (`chord_reaches_nobody`); the machine in focus hears Control and Alt, because nothing sets them apart
before Escape comes.  A listener that loses the focus is told that every key went up that it takes to be held, and the one that
gains it is told of none.  So after any run a listener takes a key to be held only if it has the focus, was told of the key,
and the key is held (`believed`, `focus_change_releases`).  The program that hears the keyboard cannot wait for a machine, so a
machine may lose events; `settle` is what to tell it then, to have it believe what holds (`settle_settles`).  The core looks at
one word of 64 keys at a time, and `settle` takes a round for each key that changed (`key_correct`, `say_correct`).  On the
test bench the events come from a script; no program reads a real keyboard yet.

`odo-seat` decides who gets the focus.  Only while Odo hears, a digit chooses the window with that number, and so does a click on a
window; the window comes to the front.  A machine is told where the pointer is in its own picture, and of a wheel or a button that
goes down only while the pointer is on that picture.  It is still told that a button went up elsewhere.

## 6. The manifest

The manifest describes a whole system: programs, virtual machines and their
virtual CPUs, memory, devices, interrupts and channels, the windows on the screen,
and the hash of every image.  `Odo.Spec.Manifest` states its binary layout, the 46 reasons to refuse
one, and `policyOf`, the authority each program is meant to have.

**Flows.**  Programs belong to domains, and a domain has one of the kernel's
security labels.  It also lists the domains its information may reach, and that
list must be exactly what the labels permit, so a flow nobody wrote down is
refused.  In a well-formed manifest a program can write, signal or call only
where its domain declares a flow (`WellFormed.undeclared`).  The kernel's four
labels allow at most two domains with no flow either way
(`Odo.System.no_three_apart`; X10).

**Memory and devices.**  Every region has one owner, a program or a machine, and
no two overlap.  Only programs can be given a share, so a guest never sees
another guest's memory (D5), and a machine's private memory is shared only if it
is marked exposed (D10).  A device that masters the bus is never a machine's
(D12).

**What a guest is started from.**  A machine's row names its kernel, its initial file system and its
command line, each an image with its hash.  It says whether the guest has a disk and the development
console, the address of its network device if it has one, and whether an access to an address where
nothing is ends the guest or is only refused, and whether a guest that ends by itself is started again.  Two machines never have the same address, and one of a
group is refused.

A machine's RAM is its regions of memory put one after another, in the order of their addresses, from
where a guest's RAM begins.  So it has no hole (`ram_covered`).  Each device has its pool where
the board has it (`WellFormed.pool_there`), in a region that may be shared, or the devices have one in common, the machine's first
region (`WellFormed.common_there`); and no other RAM is in
one, unless the machine is marked exposed (`WellFormed.shared_is_pool`).  The pool of a window holds every picture
that is kept (`windowPool_fits`), as Linux's driver needs.

`Odo.Spec.GuestPlan` puts what the manifest says of one machine together, and `board_valid` proves that
its board is one that a guest can have.  `odo_monitor::Board::of` makes both what the guest's device tree names
and what the monitor answers from that one plan, so they cannot differ.  The manifest does not
say which program carries the frames.

**Disks.**  A disk has a row with the program that serves it and how many sectors it has, and an extent has one with its machine, its
disk, its first sector, how many there are, and what the machine may do there: write, only read, or write to sectors elsewhere, whose first is
the last word.  No sector that is written for one extent is in another or written for it, and all of a machine's are of one disk, so
`Odo.Spec.Extent.ofManifest` gives each machine a disk of its own.  Information must be allowed to flow both ways between the domain
of a machine and that of the program that serves its disk.  With the kernel's labels this means that they have the same one, so
machines that must be apart need a disk and a program each (X10).

**Time.**  The budgets on each core must fit in that core (`WellFormed.admitted`),
so four cores can be used in full.  That is the manifest's rule: the kernel takes
each budget the manifest accepts (`Odo.System.budgeted_admitted`) and does not add
them up.  The validator carries one word through the programs and the virtual CPUs,
with 16 bits for what each core has given out.

**The desktop.**  A manifest may have one screen and one seat, which are the work of
two programs: the one that draws sees no key, and the one that hears sees no picture.
A machine may have one window, with a name of up to 16 letters, digits and hyphens, a
color, a largest size and a number of picture slots, and it may be allowed to hear the
keyboard.  No two windows show the same name in the same color
(`WellFormed.look_unique`).  A window's pictures are in a region that a program of the
machine's own domain holds and that no other window names (`WellFormed.pictures_own`);
the screen's program is given a share of it to read.  A window is refused where its
machine's label does not let information flow to the screen, and hearing where the
seat's label does not let it flow to the machine.

`Odo.Spec.Windows` says who draws each pixel: Odo's bar, a window's frame, a machine's
picture or the ground, by the window in front that covers it.  Every pixel has one owner
(`pixel_has_one_owner`), and a machine's picture is seen only inside its own place, never in
the bar, in a frame or over a window in front of it (`frame_is_ours`).  Every window is
wholly on the screen, whatever place was wanted.  The core answers for a pixel and as much
of the line to its right as the same one draws (`ask_correct`), so a line takes at most four
answers for each window and one more (`goes_bounded`).

`odo-compositor` draws what the core says.  A frame has its window's color and name.  While a machine hears the keyboard, all of
the bar has the color of its window and shows its name.  While Odo does, the bar is dark and lists the windows, each in its color with
the digit that chooses it.  The letters are Odo's own, and any two of them differ in at least three pixels.  So far it draws on the test
bench only, into memory that no screen shows.

**Validation.**  The core checks one row at a time and the Rust face loops over
the tables.  `validate_iff_wellFormed` covers the loops as they are written in
Lean; the Rust loops are the same by review, and by 6,178 manifests replayed on
the host and on the target, among them one for every reason to refuse.

**Images.**  The manifest names each image by its SHA-256 hash, the only
cryptography in Odo (D13).  `LeanSha256.Spec` (D33) is the function of FIPS 180-4 for
whole bytes.  Its two tables are proved to be the roots of primes the standard
defines them as, and it gives the hashes NIST publishes.  `sha256_eq_spec` proves
the core and the loops around it, as they are written in Lean, for every message
the standard allows.  An image is read once, where it lies.  `odo-kernel-loader`
hashes a guest's kernel before it reads anything else of it.  No component hashes an
image at run time yet: that is VM11.7 and VM18.4.

## 7. Memory grants

`Odo.Spec.Grant` says which domain owns which physical block.  Each domain has a
reserve, built from its own allotment of memory, kernel object ids and capability
slots.  The memory is one of Cada's proved block trees over physical addresses, and
Cada's theorems are applied to it directly.

**Steps.**  A demand is admitted whole or refused whole, before any kernel call.
Then each change is one step, which is one kernel call: the reserve names the
step, and commits it only when the kernel has accepted it.  A refused step changes
nothing (`abort_unchanged`), and an admitted demand can always be finished
(`admitted_step`, `admitted_finishes`).

**Divided memory.**  Every block of a domain's tree, divided or not, is an untyped
object in the kernel with an id and a slot of its own, so a split makes two objects
and a merge ends two.  A demand is admitted with two ids and two slots set aside for
the most splits it can need, which is Cada's `mostSplits`, so the kernel is never asked
for a split without room for its halves (`split_has_room`).  A merge gives two of each
back at once.  Each step goes towards the block that needs the fewest merges, by Cada's
`planCheapest`.

**Safety.**  After any calls by any domains, valid or not, no two granted blocks
share a byte (`grants_disjoint`), and a domain's bytes, ids and slots add up to its
allotment (`reserve_conserved`).  A call's answer depends on its own domain's
reserve alone (`grantResult_local`, `run_local`), so one domain's use of memory
tells another nothing through this interface.

**Return.**  Granted memory is granted again only after the kernel has revoked and
then reset it (`regrant_after_reset`).  Returned memory stays divided until its
blocks are merged, when a demand needs it or when nothing is waiting (`tidy`).
Returning everything and making those merges gives the domain the reserve it started
with (`returnAll_restores`).

**Admission.**  A demand is refused only when it has to be, also when blocks are
already granted.  With no demand waiting, `ask_accepts_iff` says that one is admitted
exactly when its ids and slots are left, with those of the splits it can need, and some
arrangement of its blocks is free.  Once `tidy` has no merge to name, that number of
splits is the exact one (`ask_accepts_iff_tidy`).  When merges must come first, it is
enough but can be high: it is at most the splits that the tree has room for, and at most
those between the largest free block and each block wanted.
With nothing granted, `ask_accepts_iff_counted` says the same by counting bytes.

**The code.**  `tree_runs` proves that calls of Cada's compiled block tree can bring
it to every memory state a reserve reaches.  Cada proves that its compiled `fits`,
`most_splits` and `plan_cheapest` answer as the functions that `ask` and `next` use
(`fits_eq`, `mostSplits_eq`, `planCheapest_eq`).  No Odo program holds reserves yet.

**In the kernel's terms.**  `grantedUntypeds_disjoint` applies Cada's theorem and
concludes in the form of seLe4n's own `untypedRegionsDisjoint`: kernel untypeds that
cover two granted blocks have disjoint regions, after any calls.
`runningUntypeds_disjoint` says the same of the blocks in the memory of two domains'
compiled trees.  That the kernel's untypeds cover the granted blocks is a premise
(`Covers`), which the boot plan has to show (MM3.4).

## 8. Slot pools

`odo-pool` is a fixed number of slots over Cada's proved pool, in memory given at the
start.  Inside a component a held slot is a value with one holder.  Outside it a slot
is a ticket of two words: the pool's name and Cada's handle.  Any two words may be
asked about, and a ticket is good only for the holding it was made in.

**Runs.**  A pool can be started to hand out runs too: slots side by side in one
aligned group of 64, all of them or none.  `SlotTable::take_run` gives a kernel call
that makes several objects its consecutive slots.

**The pool's name.**  A handle from Cada counts how often its slot was given back,
and a component that restarts counts from zero again.  So each pool has a name that no
other has: 48 bits that number the component's start, then 16 that number its pools.
The name is fixed when the pool starts, and Cada's core compares it: a ticket with
another name is refused for ever and changes no slot (`other_name_stale`).  That names
differ is Odo's part, and tests show it.  A name is no secret, so a client that is not
trusted has a pool of its own.  Whoever starts a component gives
each start a new number; until a manager does (VM18.7), that is a registered debt.

## 9. Assurance

- Lean: no `sorry`; no axioms beyond `propext`, `Classical.choice`,
  `Quot.sound` (`tests/AxiomAudit.lean`).
- Lean: specifications do not import the code they specify, and only
  `Odo.System` reaches the kernel (`tests/ModuleAudit.lean`); all that an exported
  function of a core reaches is in a file for cores, and none of it in a specification or
  a proof, and no other code runs in the place of what is proved (`tests/CompiledCode.lean`); every theorem a
  public claim cites is restated in `tests/TheoremSurface.lean`.
- Rust: `unsafe` only to declare a linked core, in the bare-metal test
  program and the test bench, and in the runtime's entry and shared-memory modules
  (`scripts/check_unsafe_census.py`); no
  third-party crates; no library or program refers to Rust's allocator
  (`scripts/check_no_allocation.py`), and a guest exit and an I/O path
  allocate nothing by design (D18); overflow checks in release builds.

Claims and their evidence are indexed in `docs/CLAIM_EVIDENCE_INDEX.md`.
