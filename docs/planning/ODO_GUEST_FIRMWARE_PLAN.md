# Guest firmware: booting Odo's guests with lean-boot

> **Part of**: WS-VM ([`ODO_VMM_WORKSTREAM_PLAN.md`](ODO_VMM_WORKSTREAM_PLAN.md)), whose rows
> carry the work.  This document says why, and what each fix does to the specifications and
> the proofs.
> **Decisions**: D24, and D27 for §4.
> **Pin**: `firmware/lean-boot.json`, held by `scripts/check_guest_firmware.py`.
> **Read at**: lean-boot `7222794` (0.10.0), Odo `1566c50` (0.1.39), seLe4n `7658450`, and Linux
> 6.12.117 as Debian packages it; §3.7 at lean-boot `c6bfc33` (0.15.1), whose contract 0.15.2 leaves as it was.

[lean-boot](https://github.com/swva-technologies/lean-boot) is UEFI firmware for a guest.  It
lets an unmodified disk image of a distribution boot: the firmware finds the boot loader on the
disk, and that starts the distribution's own kernel.  Its `docs/PLATFORM_CONTRACT.md` says what
machine it needs; G1 to G11 below are the numbers of that document's section 9.

## 1. The rules

1. **The firmware is guest code.**  It runs at EL1 in the guest and is replaced by whoever
   configures the guest.  The monitor has no UEFI service, and there is no call between the two but
   what any guest has: PSCI and the devices in the device tree.
2. **No theorem rests on it.**  T6 speaks of whatever code a guest runs.  Nothing lean-boot proves
   or promises is a premise of an Odo theorem.
3. **Its code is never linked.**  Odo loads a file.  The dependency gate refuses its crates and its Lean library.
4. **A fault in it is reported to lean-boot,** with what the debug console printed, and is not worked
   around in Odo.

## 2. What fits already

* **Loading.**  The image has the header of an arm64 `Image`.  Odo's own loader takes it, against
  the pinned hash, into a guest of 8 MiB with a device tree of 2 MiB:
  `scripts/check_guest_firmware.py build` checks this in Tier 3.
* **Measurement.**  The manifest names the image by its hash, as it names a kernel (T8).  What the
  firmware then reads from the disk is not measured: with lean-boot, T8 covers the firmware and
  the device tree, and not the guest's kernel.
* **Power calls, the virtual timer, the distributor's registers** up to `0xcff`: specified as
  the contract needs them.

## 3. The gaps

"Open" was checked in the code at the commit above.

| Gap | State | Fix | Row |
|---|---|---|---|
| G1. No device offers `VIRTIO_F_ACCESS_PLATFORM` | Fixed in the transport (v0.2.2), and the device tree says what the devices reach (v0.3.3) | §3.1 | VM15.4 |
| G2. A queue outside the pool is accepted | Fixed (v0.2.2) | §3.1 | VM15.4 |
| G3. Memory attributes and cleaning | Open; the mappings are planned in seLe4n, the cleaning is possible since its v0.38.12 and not written | §3.2 | VM12.8, VM15.4, X16 |
| G4. Status reads 0 before the backend let go | Fixed in the transport (v0.2.2); holding the write is open | §3.3 | VM15.5 |
| G5. `/chosen/stdout-path` | Closed for the development console (v0.3.2); open for the virtio console | §3.4 | VM16.3 |
| G6. The clock's type | Closed on the test bench (v0.3.8) | A PL031: lean-boot drives it, and Debian, Ubuntu and Fedora all build its Linux driver | VM16.11 |
| G7. Block and console features, queue limits, empty slots | Open.  `Odo.Spec.VirtioDevice` has the fields, and nothing says which bits are offered | Block offers `SIZE_MAX`, `SEG_MAX`, `BLK_SIZE` and `FLUSH`, console `SIZE`; every queue takes at least 64 entries; an empty slot has no node | VM16.3, VM16.7 |
| G8. The pool's size | Open: the manifest names the pool's region (v0.3.1), and the validator takes 8 MiB only.  Closed for the window of §4.1, whose size is its region's (v0.3.3) | The size of that region, 64 MiB unless it says otherwise; that is the size lean-boot tried with all three distributions.  The firmware alone needs 276 KiB with one disk | VM15.4 |
| G9. A restart loses UEFI variables | Closed on the test bench (v0.4.4), for a guest whose manifest asks for it; without it each boot takes the disk's fallback path | A disk of their own, §3.7 | VM16.16 |
| G10. The state at entry | The placement is specified; the registers are not | §3.5 | VM12.8, VM18.3 |
| G11. An access to an unclaimed address | Manifest policy (VM12.4) | None: the firmware makes no such access | none |

Two things that the contract does not list were found on the way: §3.6, and Debian's and Fedora's
kernels, §4.

### 3.1 The pool is offered, required and checked (G1, G2)

**The fault.**  Linux sends a virtio device's queues and buffers through its DMA interface, and so
through the restricted pool, only if the device offers `VIRTIO_F_ACCESS_PLATFORM`, bit 33
(`virtio_has_dma_quirk`, `vring_use_dma_api`).  Without it, it hands out addresses anywhere in
RAM.  Under D10 the backend sees the pool alone, so it refuses each request, while the monitor has
already told the guest that its queue is ready.

**The fix.**  A device is one of two kinds, and the kind gives both what it offers and which
memory its queues may lie in:

| Kind | Bit 33 | A queue must lie in |
|---|---|---|
| confined, the default | offered and required | the pool |
| of an exposed machine (D10's opt-in) | not offered | the guest's RAM |

A driver that does not take bit 33 from a confined device sees `FEATURES_OK` read back as 0.
A queue outside the pool sees `QueueReady` read back as 0.  Both refusals are visible, and both are
what the standard tells a driver to check.

**Specification** (done, v0.2.2).  `Queue.valid`, `write` and the rest take a `Map` already and ask only whether
an area is RAM in it.  So they stay as they are, and what changes is the map they are given:
`reach` is a map whose one entry is the pool, or the guest's map.  `Device.confined` sets bit 33 in
`offered` and `required`.

**Proofs.**  `transport_eq_spec` and `enabled_is_valid` hold for every ordered table, so they apply
to the pool's table unchanged.  Two corollaries are new: past the agreement of features a confined
device's driver has taken bit 33 (`confined_agrees`), and each area of an enabled
queue lies in the pool (`confined_in_pool`).  VM15.4's
`backendAccess_in_pool` uses the second.

**Code.**  The core does not change for this.  The Rust face's `Transport::confined` takes the pool once and
keeps it, so that a monitor cannot have a confined device's queues checked against the guest's map.

**The device tree.**  `/reserved-memory` with one `restricted-dma-pool` node, and
`memory-region` on each virtio node.  The nodes join `Odo.Spec.Board` with the devices, so
`Guest.Valid` gains that the pool is whole pages inside RAM and apart from the kernel, the
initial file system and the tree.  `words_eq` and `read_words` are proved again for the longer
tree, and `KernelImage.place` keeps out of the pool because it is given the region beyond it.  *Built (v0.2.12) for one
disk*, on the test bench: the pool is the bottom of RAM, as the window of §4 is, so its place never
changes.  It is 8 MiB until the manifest says.

### 3.2 One view of memory (G3)

Three separate things have to agree.

* **How a backend maps the pool.**  seLe4n already maps RAM as normal write-back memory and nothing
  else, for native programs (`frameMappingAdmissible`) and, in its plan, for guests (VZ3.5).  VM6.1's
  descriptor must also say *inner shareable*, so that all cores see one memory.  The spec of
  VM15.4 states both as what the pool rests on.
* **How the guest maps it.**  On arm64 Linux maps a device's queues uncached unless its node has
  `dma-coherent`.  A backend that uses the cache would then not see them.  Every virtio node has
  the property.  In the tree's specification it is one property with no value; the proofs of §3.1's
  tree cover it.
* **What the guest reads before its MMU is on.**  Those reads go past the cache.  The loader writes
  through it, so the guest could run bytes that are not the ones that were hashed.  Before the
  first instruction the loader has to clean the kernel's whole extent (`Header.extent`, not only
  the file) and the device tree to the point of coherency.

**The cleaning can be written now; the mappings still wait for seLe4n.**  seLe4n leaves
`SCTLR_EL1.UCI` clear, so `DC CVAC` in a user program traps, but since v0.38.12 it cleans for the program:
`page_clean_data` on a frame, or `vspace_clean_data` on an address space (outside need **X16**, met).
A call covers at most one page, so the loader makes one for each page of the extent and of the tree.
X16 also asks that the kernel go on cleaning a frame it has cleared before a guest gets it, when
the clearing moves out of the carve (seLe4n's VZ5.20): a guest whose MMU is off would otherwise read
what the frame's last owner left in memory.

**Specification and proofs.**  `Odo.Spec.KernelLoad` gains the list of ranges to clean, with a
theorem that they cover the kernel's extent and the tree.  T8's statement gains a third obligation
beside its two: the cleaning comes after the last write and before the start.  That a clean makes
memory hold what the cache held is the architecture's, a named hardware contract.

### 3.3 A reset is finished when the backend has let go (G4)

**The fault.**  `writeStatus` shows 0 at once and tells the backend by `Effect.reset`.  A guest may
reuse the queue's memory as soon as it sees 0, and the backend may still write there.  The harm
stays inside that guest's pool.

**The contract offers two answers, and only one works.**  Reading a nonzero status until the
backend is done fails with Linux: its virtio-mmio driver writes 0 and goes on without reading the
register back (`vm_reset` in `virtio_mmio.c`).  It would reuse the memory at once, and its next
status write would be lost.  So the monitor **holds the guest's write** until the backend has
answered that it let go.  Only the processor that wrote waits: its handler thread keeps the reply, and the
VM's server goes on serving the others (D9).

**What letting go means** is in the [memory plan](ODO_MEMORY_PLAN.md) §4.7: neither the backend nor a
device it drives will touch the guest's memory again.  The backend waits for its device, and the
monitor waits for the backend.

**A backend that does not answer** must not hold a guest for ever.  After a time limit the write is
answered, and status reads `DEVICE_NEEDS_RESET`, not 0, until the backend lets go.  The limit frees
the guest's processor only: a slot that waits for the device stays closed.  lean-boot
waits for 0 and gives the device up.  Linux may reuse the memory, which costs it nothing that a
faulty backend could not do to the pool at any time.

**The same fault in one queue.**  A driver may also turn off a single queue by writing 0 to
`QueueReady`.  `setReady` showed 0 at once there too, and gave no effect at all, so the backend never
heard of it.  Linux and lean-boot reset the device first and do not meet this.  It gets the same
answer: an effect `stop queue`, and the write held until the backend has let go.  Until then the queue reads as enabled.

**Specification** (done, v0.2.2).  `Phase` stays.  `State` gains `releasing : Bool`: set by a reset of a device that was
started, cleared by a new device event `released`.  While it is set, `status` has bit 6, and no
step can be taken.  A device that was never started was told of no queue, so its reset finishes at once.  The
condition is the start and not an enabled queue, because a queue that is being turned off may still be in use when the reset comes.

**Asked once.**  A second reset while the first one waits tells the backend nothing, and its write is held too.  If it did, the backend would answer
twice, and the second answer could be taken for the answer to a later reset, while the backend held the queues of the
start between them.  For the same reason a backend has to answer in the order in which it was asked (VM15.5).

**Proofs** (done, v0.2.2).  `WellFormed` gains that the phase is `reset` while `releasing`.  `writeStatus_in_order` stands.  A new
theorem is the point of it: if status reads 0, the backend holds no queue (`zero_after_run`, over any run of the linked
core; `off_is_let_go` for one queue).  The core keeps the flag in a free bit of its status word.  The vectors gain both events.

### 3.4 What `stdout-path` names (G5)

It names the virtio console's node, on every board that has one.  It is the truth, EBBR asks
for the property, and it does no harm: Linux matches it only against drivers that register a
console for their own node (`of_console_check`), which `hvc0` does not.  A kernel's messages on
`hvc0` therefore need `console=hvc0` on the command line, which with lean-boot is the
distribution's boot loader's to give.  VM12.10's development UART takes the property over where a manifest
turns it on.  In the specification `chosen` gains one property, and the tree's proofs are run again.

VM12.10's UART has the type `arm,pl011`, because lean-boot prints its debug console there.

*Built (v0.3.2)* for that UART.  Two things showed when distributions were tried with it.  Debian's boot loader names no console on
the kernel's command line, so without `stdout-path` its kernel is silent.  And Linux's driver of a PL011 refuses one
without a clock, though this console has no line whose speed a clock could set.  The tree therefore has a fixed
clock of 24 MHz beside the console, `uart-clock`, and the console names it as its `uartclk` and its `apb_pclk`.

### 3.5 The state at entry (G10)

A new specification of a virtual processor's first state, which VM18.3's reset state then
extends: EL1h with all interrupts masked, the MMU and both caches off, the entry point, the
tree's address in `x0`, and 0 in `x1` to `x3` and every other register, so that nothing of the
monitor's shows.  Secondary processors start through `CPU_ON` with its context in `x0`
(`Odo.Spec.Power`) and the same rest.  It is a record of constants with no core.  The kernel call that
sets it is VM7's.

### 3.6 A guest's addresses have 39 bits

`Odo.Spec.Board` let RAM end at 2^40 until v0.2.2.  D6 gives a guest 39 bits, and lean-boot maps no more, so
the board's limit is now 2^39, in `Guest.Valid` and in the core's check.  Nothing reaches it on a Raspberry Pi 5, whose RAM is at most 16 GiB.

### 3.7 A disk for the firmware's variables (G9)

`BootOrder`, `BootNext` and the like would be lost at a restart, because VM18.5 clears the guest's memory.  lean-boot keeps
them on a small disk that only it uses; section 11 of its contract says what it needs.  Built in v0.4.4, on the test bench:

* **The manifest** gives a machine the disk with `variables = [...]`, extents of a real disk as its own disk has them, of at least
  1 MiB each (`VariablesSize`).  An extent has a word that says which of the two disks it is part of.  The two may lie on different real disks.
* **The device tree** has one more virtio node, the last, at `0x0a010000` with interrupt 42, whose `status` is `reserved`, so that an
  operating system leaves it alone.  lean-boot waits for no interrupt; the binding wants one, and the monitor has it.
* **Its pool** is 2 MiB at `0x41000000`, and the window's pool moved up by as much.  A guest whose other devices have a common pool has it too: the firmware's
  runtime part drives this disk while the operating system runs, and by then the common pool is the operating system's.  There it is the first 2 MiB
  of RAM, and the common pool comes after it.  `variables_there` and `common_there` say that no other device shares it.
* **To the monitor** it is a second disk, with the transport and the core of the first (`Virtio::Variables`), and to what serves it one more
  `odo_disk::Disk` with extents of its own.

The registers and the pool are each in 64 KiB frames that nothing else shares, as lean-boot asks, for a kernel with pages of that size.
Nothing in Odo reads what is on the disk.  It changes what a guest boots next, so a guest can change its own next boot with it, as it can through its own disk; T8 measures neither.

`scripts/run_distribution.py` has Ubuntu, Debian and Fedora set a variable, and finds it after a `SYSTEM_RESET` and after a new start of the bench.
What a real disk's program owes such a disk is a row in [`REGISTERED_DEBT.md`](../REGISTERED_DEBT.md).

## 4. Two distributions cannot use the pool

Built in v0.3.3, where the code and the manifest call the window of this section the devices' **common pool**, since "window" there means
a guest's window on the desktop.  `Odo.Spec.Board` has the nodes, and `read_words` proves that the tree says them.

Linux uses a `restricted-dma-pool` only if it was built with `CONFIG_DMA_RESTRICTED_POOL`.  Read
from the distributions' own arm64 kernel packages on 2026-12-26:

| Kernel | `CONFIG_DMA_RESTRICTED_POOL` |
|---|---|
| Ubuntu 24.04, `6.8.0-163-generic` | set |
| Debian 13, `6.12.117+deb13-arm64` | not set |
| Fedora 45, `7.2.11-300.fc45` | not set |

Ubuntu's kernel from the day of the release, `6.8.0-31`, has the option and stops at the first device with a pool:
`rmem_swiotlb_device_init` uses a list that nobody made (seen on the test bench).  `6.8.0-151` works.

Debian and Fedora leave the pool alone and use all of RAM.  QEMU could not show this, because its
devices reach all of RAM too; lean-boot's contract says so in its section 8.  With §3.1 their
drivers are refused at the first queue, instead of failing at every request.  lean-boot itself does use
the pool, so each would start its firmware and its boot loader, and stop in Linux.

The owner chose the window of §4.1 for them on 2026-12-26 (D27).  §4.2 compares it with the other ways, and §4.3 says how the numbers were taken.

### 4.1 A window that a stock kernel keeps to

Linux has had a bounce buffer of its own for much longer than it has had restricted pools: SWIOTLB, for devices
that cannot reach all of RAM.  All three kernels are built with it.  So the device tree says that the
virtio devices reach only a **window** at the bottom of RAM, and the kernel does the rest:

* its bounce buffer goes into the window, because it must be where such devices reach;
* a virtio queue is allocated there, for the same reason;
* a buffer that lies elsewhere is copied through the bounce buffer, as it would be through a pool.

The backend's region table holds the window and nothing else.  D10's rule stands as it is: a backend sees the
part of a guest that the manifest gives it.  The data path stays out of the monitor (D11).

**The device tree** needs four things.  Tests showed the need for the node's type, the reservation and the contiguous
area; the need for the rest was read in Linux's source and in lean-boot's contract (its sections 3 and 5).

| What | Why |
|---|---|
| A node of type `simple-bus`, a child of the root with a nonzero `phandle` and its own `#address-cells` and `#size-cells`, whose `dma-ranges` maps the window to the same addresses.  Each virtio node names it by the first entry of `interconnects`, with `interconnect-names = "dma-mem"` and no `memory-region` | A device takes its limit from its parent for DMA.  The virtio nodes have to stay children of the root, where lean-boot looks for them.  lean-boot stops if another name comes first, and prefers a pool if a node names both.  Without the type, Linux waits for a driver of the node that never comes |
| `VIRTIO_F_ACCESS_PLATFORM`, offered and required (§3.1) | Without it Linux does not use its DMA interface at all |
| The window in the tree's reservation block, whole and in one entry | lean-boot then gives none of it out except to the devices themselves, so the kernel, which its EFI stub places at random, cannot land there.  In a test without this it did.  The EFI stub drops the block before Linux starts, so Linux can use the window.  lean-boot will not use a window for its devices that is split over several entries |
| The default area for contiguous memory (`linux,cma-default`, 32 MiB) outside the window | Linux would put 32 or 64 MiB of it into the window.  Debian then finds 4 MiB for its bounce buffer, fills it and stops |

**The firmware's own queues and buffers** lie in the window too, since lean-boot 0.10.0.  It needs 276 KiB there with
one disk and 260 KiB more for each further disk, and gives a device up rather than use ordinary RAM.  Version 0.9.0 did not know
windows and needed a restricted pool of 1 MiB at the window's start.  That pool is gone from this design, and with it a
trap: a kernel that supports pools would have chosen it, and hung.

**Ubuntu 24.04 gets the pool of §3.1, not this.**  Its kernel, 6.8, rounds the end of the window up to a power of two when it places
its bounce buffer.  So the buffer lands outside, and the guest stops at its disk.  The kernels of Debian and Fedora do not round.
So the manifest says for each guest which of the two it has (VM15.4).  A tree with both, a pool of 64 MiB in a window of 134 MiB,
starts all three distributions; for Ubuntu it exposes about 70 MiB of ordinary memory.  If Debian or Fedora turns pools on in an update, nothing
should change, since the tree of a guest with a window names no pool.

**How large the window is.**  Linux asks for a bounce buffer of 64 MiB, and halves that until it fits.  The kernel's own
queues and its pool for devices take another 2.3 MiB, and what is left over is ordinary memory.  So a good size lies just above a buffer's
size, and a bad one just below: a window of 64 MiB gets a buffer of 32 MiB, and up to 25 MiB of programs' pages.

| RAM | Window | Bounce buffer | Left over |
|---|---|---|---|
| 1 GiB | **36 MiB** | 32 MiB | 1.8 MiB |
| 512 MiB | **35 MiB** | 32 MiB | 0.7 MiB |
| 1 GiB | 69 MiB, for a guest with many busy devices | 64 MiB | 2.8 MiB |

The buffer of 32 MiB is half as much for a backend to reach.  With one busy disk it was as fast as one of 64 MiB, and never
more than 63 % full.  With three slow disks and 96 requests of 1 MiB at once it did fill.  Linux then holds requests back and
tries them again: there was no error, and memory held up as before.  A network device was not tried with a full buffer; its driver may drop packets
then.  The size is a field of the manifest.

The loader puts lean-boot above the window.  A kernel that Odo loads without firmware is not to have a window: it would honour
the reservation, and so have no room for its bounce buffer.  Odo cannot tell which of the two an image is, so nothing refuses that manifest;
the guest finds no working device, and no other guest is harmed.

A guest with a window for its devices has no window on the desktop, and the validator refuses the two together.  The size above
was chosen for a disk, and the pictures of a screen would need as much again, or fill the bounce buffer.
`docs/REGISTERED_DEBT.md` has a row for it.

All the devices of a guest share the window, where each has a pool of its own otherwise.  So what serves the disk can read and change the frames
that the network device's driver put there, and the other way round.

**What the window does not promise.**  A restricted pool holds only what a driver put there.  A window
also has a little ordinary memory, which Linux gives out last.  Linux keeps back 1/256 of the memory
above for the devices, so if the free rest of the window is smaller than that, nothing else was
found there, even with memory short.  That is how Linux behaves today, and no contract.  If the rest is too large, up to a few MiB of
programs' pages and a few page tables land where a backend can write.  The harm stays inside that guest.  No theorem of
Odo's speaks of what a guest puts into its window, nor of what it puts into its pool.

**Specification and proofs.**  `Device.reach` of §3.1 is the window's map instead of the pool's, and its two
corollaries are the same.  The board gains the window, whole pages at the bottom of RAM, apart from the
kernel, the initial file system and the tree, and the nodes above; the tree's proofs, which §3.1 redoes anyway,
cover them.  `backendAccess_in_pool` is stated of the region that the manifest names.  No core is new, and T6 does not change.

### 4.2 The ways compared

| | What a backend reaches | Instructions added to a read of 4 KiB / 64 KiB / 1 MiB | Monitor on the data path | New proofs |
|---|---|---|---|---|
| **The window** | 36 MiB: buffers, queues, and a spare 1.8 MiB | 5,000 to 13,000 / 54,000 to 83,000 / 0.7 to 0.8 million, measured, in the guest | no | the tree's |
| All of RAM (D10's opt-in) | everything | 0 | no | none |
| Pages mapped for each request | the pages of the buffers in flight, and what else is on them | 86,000 / 730,000 / 11 million, estimated from measured calls, in the kernel; waking the monitor comes on top | yes, twice a request | a core that reads and checks the queue, and a second queue of the monitor's own |
| Copying in the monitor | the pool | about the window's copy, and waking the monitor; estimated | yes, twice a request | the same, and the copy |
| A kernel built with the option | the pool | about the window's | no | none; but the images are no longer the distributions' own |

**Mapping for each request** was the first idea for a better way.  It would work, but it costs about ten times the copy it
saves.  One page needs a map and an unmap, 19,000 and 24,000 instructions, and copying a page costs less than either.
The smallest request touches two pages, because its header and status lie on a page of their own.  It
is no tighter in kind either: a page of 4 KiB is the least that can be mapped, and what lies beside the
buffer comes with it.  Two more things would be needed: a queue for the backend that is the monitor's
copy, since the guest can change its own after it was checked, and frames of 4 KiB for guest
RAM, against D20.

### 4.3 How this was measured

On 2026-12-26, on an emulated Cortex-A76 with 1 GiB of RAM, two processors, two disks, a console and entropy,
with lean-boot 0.10.0 and the unmodified disk images that its `scripts/distributions.py` names.  QEMU 8.2.2 was
changed so that its virtio devices **fail** on any address outside the window, instead of reaching all of RAM.  Not one
address was outside.  Nothing of this ran under Odo or on hardware; §5 says what does since.

| Guest | Window or pool | Ordinary memory found in it, with memory short |
|---|---|---|
| Debian 13 and Fedora 45, 1 GiB | window, 36 MiB | none |
| Debian 13, 512 MiB | window, 35 MiB | none |
| Debian 13, 512 MiB | window, 36 MiB | 132 KiB |
| Debian 13 and Fedora 45, 1 GiB | window, 64 MiB | 25 MiB each |
| Debian 13, 512 MiB | window, 67 MiB | none |
| Debian 13 and Fedora 45, 1 GiB | window, 69 MiB | none |
| Debian 13 and Fedora 45, 1 GiB | window, 70 MiB | 28 KiB each |
| Ubuntu 24.04, 1 GiB | restricted pool, 64 MiB | none is possible |
| Ubuntu 24.04, 1 GiB | window, 70 MiB | it stops at its disk |

All but the last started and did their work, with interrupts by level and no restricted pool beside the window.  Three rows more were measured with
lean-boot 0.9.0 and a pool of 1 MiB in the window: at 80 MiB, 8.4 MiB of ordinary memory for Debian and Fedora; with a pool of 64 MiB in a window of 134 MiB,
0.2 to 0.3 MiB for both, and about 60 MiB for Ubuntu.

The heavy runs, at 36 and 69 MiB, had 64 or 96 programs' threads at once on one disk or three, 8 GiB read and written in each, half of it with memory
short.  In two of them, at 35 and 36 MiB, each disk was held to 40 MB a second.
With 512 MiB of RAM the first of those was stopped by Linux for want of memory, since the test itself took all of it; with 100 MiB
left free it finished.

Each run read about 400 MiB and wrote 128 MiB, half of it with nearly all free memory taken by a program.  Then
`/proc/kpageflags` said what each page of the window was.  Debian also ran with a network
device, whose receive buffers all lay in the window; no packet was exchanged.  Debian offered only a restricted pool
stops at its first device, which is the failure this section began with.  One run of Fedora ended in its emergency mode
while three machines and a build shared the host; the same run alone passed.

* **Instructions in the guest** are the processor's own count, for Debian, with the window and without, over 2,000 reads of 4 KiB, 1,000 of
  64 KiB and 128 of 1 MiB.  They were taken with a window of 70 MiB and lean-boot 0.9.0.  The two ends of a range are from an idle guest and one short of memory.  They include whatever else
  the guest did meanwhile.
* **Instructions in the kernel** are the time of one `vspace-map` and one `vspace-unmap` in seLe4n's own exerciser image at
  `d152718` on QEMU's `virt`, whose clock there counts instructions: 1,210 and 1,484 ticks of 16.  They are maps of a program's own
  space; the calls take no batch.
* **Not measured:** time on a processor.  An instruction that copies may miss the cache, and one that invalidates a TLB waits for all
  cores, so the ratio on a Raspberry Pi 5 will differ.  VM19 measures it there.

## 5. Starting it

On seLe4n nothing here can run yet: at the pinned commit it has no virtual processors (X1).  On the test bench (D31)
Ubuntu 24.04 goes from the image that Canonical publishes to its login prompt since v0.3.2, with 512 MiB, two processors and the 8 MiB pool
(`scripts/run_distribution.py`).  Nothing in lean-boot or in the image had to be changed.  Since v0.3.3 Debian 13 and Fedora 45 do the same with the
window of §4.1, of 35 MiB.  The same Debian with the pool of 8 MiB finds its disk and never mounts it, and with a tree that lets the devices reach all
of RAM lean-boot's own queue is refused.  How much ordinary memory lands in the window when memory is short was not measured again under Odo.
The order on seLe4n:

1. **Interrupts by level** (VM16.14).  Odo's virtio lines are level-triggered.  Since 0.10.0 lean-boot's own
   tests start all three distributions with such lines on QEMU, where a line stays up until it is acknowledged.  Odo's distributor is what gives a guest its levels, so the emulated board
   can test this: a line that stays up is delivered again, and one that drops before it is
   acknowledged is taken back (`lowered_is_withdrawn`).
2. **A small disk** (VM16.14): firmware, console and one UEFI program.
3. **The three distributions** (VM16.15), as they were released, pinned by lean-boot's
   `scripts/distributions.py`: Ubuntu 24.04 with the pool, Debian 13 and Fedora 45 with the window of §4.1.
4. **Cache maintenance** (VM21.1, on the board).  QEMU models no caches, so no emulator can test it.
   On the board it comes first, before the small disk and the distributions, together with the cleaning of §3.2.

A guest for a distribution gets 512 MiB and the pool on top.  Those sizes need 2 MiB frames (D20, X8).

## 6. Moving the pin

Change `commit` and `sha256` in `firmware/lean-boot.json` together, and `LEAN_BOOT_COMMIT` and
`LEAN_BOOT_IMAGE` in `scripts/test_gates.py`.  Then run `scripts/check_guest_firmware.py build`.
Read what changed in lean-boot's `docs/PLATFORM_CONTRACT.md` before.
