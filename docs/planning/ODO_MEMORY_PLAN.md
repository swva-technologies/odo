# WS-MM — Memory: grants, slot pools and the region heap

> **Workstream**: WS-MM (how Odo owns, divides and returns memory).
> **Status**: the live status is the workstream index in
> `docs/REGISTERED_DEBT.md`.
> **Baseline**: Odo `v0.1.0` (`8fe2600`), seLe4n `v0.37.177` (`b0d3c8f`),
> Cada `eb03d5f7f9c1d9a14e85d38bff3c8efe43c15419` (`v0.19.3`). Cada is the new
> name of Topomalloc.
> **Homes**: `Odo` for every MM row. The two proved allocator primitives are
> Cada's (§6, needs Y1 to Y4 and Y7 to Y14) and the kernel rows are seLe4n's WS-VZ (Y5, Y6).
> **Rows**: phases MM1–MM7, numbered in the order they are implemented. A row
> consumes only lower-numbered MM rows, and the WS-VM rows and outside needs
> its *Needs* cell names. §7 says where each phase sits in WS-VM's schedule.
> **Decisions**: D18, D19 and D20, decided by the owner on 2026-12-23, and
> D21 on 2026-12-24 and D25 on 2026-12-26, stated in §4 of the [WS-VM plan](ODO_VMM_WORKSTREAM_PLAN.md).

## 1. The shape of the answer

Memory questions split by authority, and each half has a different best answer.

| Layer | Question it answers | When it runs | Cost it may have |
|---|---|---|---|
| **Grants** | Which domain owns which physical block? | Boot, VM create, VM destroy | Kernel calls, bounded by the manifest |
| **Slot pools** | Which slot of my own memory is free? | Guest exits and I/O | A few word operations: no kernel call, lock or atomic |
| **Region heap** | Where does this variable-sized setup object go? | Setup and control operations | Bounded steps: no kernel call |

Two proved primitives serve all three:

- a **block tree**: a buddy allocator over power-of-two roots;
- a **slot pool**: an occupancy bitmap with summary words.

A grant is a block tree whose splits and merges are kernel calls. A region
heap is a block tree over one fixed region, with slot pools inside its pages
for small sizes. Nothing else is proved twice.

"Slot pool" is this plan's term. D10's *restricted pool* is something else:
the part of a guest's own RAM that a backend may see.

## 2. What "optimal" means here

The goals in the order they win when they conflict, each with its measure.

1. **Least authority.** An allocator holds only its own domain's memory. No
   call's result depends on another domain (MM2.3).
2. **Nothing on the hot path that is not needed.** A guest exit or an I/O
   request makes no kernel memory call and no heap call, and takes no lock
   (MM4.5, MM5.3).
3. **Refusal only when it is true.** Placement at boot succeeds whenever any
   placement could (MM3.2), and a pool sized for its queue cannot run out (MM4.3).
4. **Fewest translations.** Guest RAM is made of 2 MiB blocks from the first
   guest (D20).
5. **Smallest proof.** Two primitives, composed.

No number in this plan is a speed claim. MM7 sets budgets from measurements.

## 3. Facts the rows rest on

- **G1. A frame is a kernel object, and objects run out first.** A frame has
  one size, 4 KiB (seLe4n's `HYPERVISOR_SUPPORT_PLAN.md`, F5), and
  `maxObjects` is 65,536 (`SeLe4n/Model/State.lean:2695`). All the frames
  that can exist cover 256 MiB, less every other object.
- **G2. What a guest costs, by frame size.** For 1 GiB of guest RAM under D6's
  three-level second stage (tables exclude the root):

  | | 4 KiB frames | 2 MiB frames |
  |---|---|---|
  | Frames | 262,144 | 512 |
  | Second-stage tables | 513 | 1 |
  | Retype calls for the frames, 26 per call (`RETYPE_FAN_OUT_LIMIT`) | 10,083 | 20 |

- **G3. An untyped is a watermark.** Its children are carved in order, and its
  bytes return only when it is reset, after every child is gone. A child
  untyped can be revoked, reset and reused at its own size without touching
  its parent. Joining two buddies is a reset of the parent.
- **G4. Object ids are a quota.** A retype draws ids from the range its
  untyped's label owns, so ids are reserved per domain, as bytes are.
- **G5. The kernel clears RAM.** Every RAM frame is zeroed at its carve. With
  2 MiB frames and the same fan-out, one call would clear 52 MiB, so the
  clearing must stop at preemption points (Y5).
- **G6. Nested untypeds have an open proof.** seLe4n's debt register rows 24
  and 27 record that disjointness across several levels of nesting is not
  proved (Y6).
- **G7. Lean's runtime contains an allocator.** Compiled cores may refer to
  it. seLe4n's VZ1.1 makes the runtime a crate whose allocator the linking
  program supplies.

## 4. The design

### 4.1 Grants

- **A demand is a vector**: blocks by order, object ids, capability slots.
  Admission checks all three before the first kernel call, so a domain never
  stops half built for want of a slot.
- **One tree per reserve.** The manifest gives each domain or VM template its
  own roots. There is no shared free list, so there is nothing to observe
  through it.
- **Boot placement is largest first.** With power-of-two sizes this is
  optimal: it succeeds exactly when, for every order *k*, the demand of order
  at least *k* fits in the roots of order at least *k*.
- **Plan, then commit.** A step names one kernel call. The tree changes only
  when the kernel has accepted it, so a refused call leaves the tree and the
  kernel in agreement.
- **Return is revoke, reset, commit**, on the granted block itself. Buddies
  merge only when a larger demand needs them, or in idle time, because each merge is
  a kernel call.
- **Dividing memory costs objects.** Every block of a tree, divided or not, is an
  untyped with an id and a slot of its own, so a split makes two objects and a merge
  ends two. A demand is admitted with the ids and slots of the most splits it can need
  (`most_splits`, Y12). That is the exact count, unless merges must come first; then it
  is no more than the tree has room for, and no more than each demand's own way down from
  the largest free block. Merging in idle time first brings back the exact count.
- **A demand makes the fewest merges it can.** Every step goes towards the block that
  needs the fewest (`plan_cheapest`, Y12). It is asked afresh before each step, so a
  step that the kernel refuses, or a restart, leaves nothing to remember.

### 4.2 Slot pools

- **Up to 64 slots per word**, with summary words above: one word for 64
  slots, two levels for 4,096, three for 65,536. A `take` is one
  count-trailing-zeros per level.
- **The lowest free slot is taken**, which keeps the working set small and the
  behaviour deterministic.
- **Two kinds of name for a slot.** Inside a component a slot is an owned,
  non-copyable value, so a double release does not compile and costs nothing
  to rule out. A name that crosses a protection boundary is a checked handle,
  a 16-bit index with a 48-bit generation. A slot retires before its
  generation can wrap.
- **A pool's name is a second word, not a range of generations.** Cada can start a
  pool in a chosen range (`start_in`), so that a restart is told apart inside the
  handle's own 48 bits. Starts, pools and releases would then share those bits: with
  room for 65,536 starts of 256 pools, a slot retires after 2^24 releases, which is
  under twelve hours at 400 a second. The starter would still have to supply a number.
  The second word costs one comparison and leaves each slot 2^48 releases, so it
  stays. Cada's core makes the comparison, and proves that a ticket with another name is
  refused for ever and changes no slot (`other_name_stale`). That no two pools share a
  name is Odo's to see to (`odo_pool::Life`): a name is needed before a pool starts, and
  a start that is refused for its size or its memory uses up none.
- **A run of slots is for setup.** `take_run` gives a retype consecutive slots, or
  none, from one aligned group of 64. Single takes can leave gaps, so a table that
  must always have a run is kept for runs of one length.
- **A slot that a device may still write is given back in two steps.** Cada's `close`
  ends the slot's handle at once and keeps the slot out of use; `reuse` lets it be taken
  again. §4.7 says who calls `reuse`, and when.
- **One owner thread** (D9). Requests from elsewhere arrive as messages, so
  the pool needs no atomic.
- **A name is not a secret**, and a ticket can be guessed. So each client that is not
  trusted has a pool of its own, whatever the names are.
- **One pool per client VM** in a shared backend, so a client exhausts only
  its own.

### 4.3 The region heap

- **One per component instance**, inside one region mapped at start, with an
  unmapped page on each side. It never grows.
- **It is a value, not a global.** There is no `#[global_allocator]`. Code
  that is not handed a `&mut` to the heap cannot allocate, and the exit and
  I/O paths are never handed one.
- **Exhaustion refuses the control operation** that asked, and the VM keeps
  running.
- **Budgets per size class** may be reserved at start; a request inside its
  budget cannot be refused, whatever the fragmentation.
- **It is built only for a named consumer** (MM5.1). If every consumer can
  use a fixed capacity, the phase closes without it.

### 4.4 Lean's runtime

In order of preference. VM2's pilot settled on the first, in a stronger form: a
core on machine words links with no runtime at all. The second stays for a core
that needs the runtime.

1. link the runtime without an allocator, so a core that could allocate does
   not link;
2. if module start-up needs cells, serve them from a fixed arena sealed before
   the component handles its first message; a later request stops the component.

A core allocates nothing in either case (D2 is unchanged).

### 4.5 The allocator inside the isolation theorem

D21 makes VM isolation one theorem from the manifest to the kernel, with the
allocator in it. Each layer of memory contributes the fact that no two owners
share a byte, and each fact is a Cada theorem applied, not restated:

| Layer | What it contributes | Rests on | Enters the theorem at |
|---|---|---|---|
| Grants at boot | two domains' blocks are disjoint, and they are the untypeds seLe4n holds | the block tree's disjointness over every run of its operations | MM2.3, MM3.4, then VM11.11 |
| Return and reuse | a destroyed VM's block reaches its next owner only after the kernel has reset it | the same, over runs with releases | MM2.4, MM6.2, then VM20.2 |
| Slot pools in a shared backend | no live slot has two holders, and a stale handle is refused | the pool's theorems | MM4.3, MM4.4, then VM20.2 |
| Region heap | live objects are disjoint and inside the region | the heap's theorems | the refinement of a component that holds one, if MM5 builds it |

The first two are about memory the kernel also tracks, so the join is a
refinement: the block tree's live blocks are the untypeds in seLe4n's state. The
last two are inside one component, which the kernel cannot see. They matter to
isolation only where a component serves two VMs. A monitor serves one, so a
fault in its own heap costs its own VM and T6 does not need it.

### 4.6 What Cada asks of its caller

Cada's theorems hold for a caller that keeps these rules. Each one has a place
where Odo keeps it.

| Rule | Kept by |
|---|---|
| A tree's roots are listed by increasing offset, and blocks never merge across two roots, so a reserve gets the largest roots its memory allows | the reserve's well-formedness (MM2.2) and the manifest (MM3.1) |
| A tree has at most 65,536 roots, and at most 30 orders between its smallest block and a root | the same |
| One `take` can need many steps, each a kernel call: up to 511 merges to rebuild 1 GiB from 2 MiB blocks | the plan and commit steps (MM2.2), bounded per step at run time (MM6.1) |
| Alignment is proved for offsets, so an address is aligned only as far as its base is | grants use physical addresses as offsets (MM2.2); the heap is told its region's alignment (MM5.2) |
| No handle outlives its pool: none is kept after a new pool starts in the same memory. A slot retires after as many releases as its pool's range has generations, 2^48 for the whole range | the pool in the runtime (MM4.1) |
| `take_many(k)` may return fewer than `k` | request tables (MM4.3) |
| `take_run(n)` needs `n` free slots in one aligned group of 64, and `n` within the batch limit the pool started with | the slot table: its limit is set at the start, and a table that must always have a run is kept for runs of one length (MM4.2) |
| `splits` refuses when merges must come first, although `fits` says yes. `most_splits` refuses nothing, and its answer is then enough but can be more than is used | `ask` sets aside what `most_splits` answers (MM2.3); the manager merges between VMs (MM6.4) |
| The heap's `free` takes an offset, and cannot tell an old owner from a new one at the same offset | an allocation is an owned value that freeing consumes (MM5.3) |
| The heap's pages are at least 512 bytes | the region (MM5.2) |
| A yes from `fits` holds while the blocks are taken largest first and nothing else is taken. Splits, merges and a step the kernel refuses do not change it | run-time admission: the demand it admitted is finished or given up before the reserve admits another (MM6.3) |
| `plan_merge` changes nothing: make the kernel call, then commit the step. Merging early is optional, and a small request may then need splits again | the manager, between VMs (MM6.4) |
| `fits`, `splits`, `most_splits`, `plan_cheapest`, `divided`, `plan_merge`, `take_run`, `release_all` and `next_used` can pass over the whole tree or pool, so none is called on a guest exit or an I/O path | the gate over the linked call graph (MM4.5) |
| `release_all` ends every handle issued before it, but only in a pool whose memory is kept. A process that lost its pool's memory must not accept handles it issued before | the backend, when a client VM goes away (MM4.3); one that restarts takes no old handle, because each start has a number and a ticket carries it (MM4.1) |
| A tree is lost with the memory of the process that held it | the manager, which rebuilds it from the kernel's answers and not from a record of its own (§4.8, MM6.5) |
| `release` and `release_all` let a held slot be taken again at once, and `release_all` leaves a closed slot closed. A slot whose buffer a device may still write is closed instead | the backend (§4.7, MM4.3) |
| The pool cannot tell when a device has finished, so `reuse` is Odo's word for it. A handle that a client sent is never a reason to call it | the driver in the backend, which alone hears the device (§4.7, MM4.3) |

### 4.7 Who waits for the device

A client can go away, or reset its device, while the hardware still writes to buffers of
its requests. Ending the handles is not enough then: a slot taken again would put
another request's data where that write lands.

**The backend waits, and nobody else can.** It holds the driver, so it alone gives the
hardware addresses and hears when a transfer ends. The monitor may be gone by then, and the
manager does not know the device.

1. **Close.** The backend passes over the client's table with `next_used`. It closes each
   held slot whose buffer a device may still write, and releases the others. All the
   client's tickets are refused from here on. A table whose slots never stand for such
   buffers is emptied with `release_all`.
2. **Go on.** The backend does not block. It serves its other clients, and the closed slots
   wait in the table, where `next_used` finds them again.
3. **Reuse.** The driver calls `reuse` for a slot in two cases only: the device reported the
   end of that slot's transfer, or the driver stopped the device and the device confirmed
   it. The driver uses the handle it closed the slot under, and never one from a message.

**No time limit ends the wait.** A device that says nothing has not finished, so its slots
stay closed. When the driver gives up on a transfer it stops the device, and
that confirmation is the second case. If this fails as well, the slots are lost until the
backend starts again, and its driver stops the device before it starts a pool.

**While slots are closed the table is smaller.** A request that finds no free slot stays in
its queue and is taken after the next `reuse`. It is not refused.

**A guest's reset follows the same rule.** The monitor holds the guest's write until the
backend has let go of the queues, for a limited time
([firmware plan](ODO_GUEST_FIRMWARE_PLAN.md) §3.3). To let go means that neither the backend
nor a device it drives will touch the client's memory again:

- If the device writes only to the backend's own memory, the backend lets go once it has
  closed the slots and stopped copying. The guest does not wait for the device.
- If the device writes straight to the client's pool, the backend lets go only after the last
  of those slots was given to `reuse`.

The time limit there bounds how long the guest's write is held. It lets no slot be
reused: status then reads `DEVICE_NEEDS_RESET`, and the slots stay closed.

**A destroyed VM's memory waits too.** Revoking a capability does not stop a device. So a pool
that a device may write goes back to the kernel's reset, and to its next owner, only after the
backend has let go of it (MM6.1). If the backend itself failed, that is after its next start
has stopped the device.

### 4.8 When the manager restarts

Decided by the owner on 2026-12-26: a manager that restarts rebuilds its block trees and
goes on, and the VMs keep running. Its memory is lost, and it may have crashed from a fault of
its own, so it trusts no record that it wrote.

**A supervisor starts it again.** This is a small program of its own, decided by the owner on the
same day. The initialiser sets it up and exits. It waits for the manager's fault and does
nothing else. On a fault it puts the manager's writable memory back as it was at the start,
from a copy it holds, and starts the same thread at its entry point (X13) with a new start
number (`odo_pool::Life`). It leaves the manager's capability slots as they are. After more
restarts in an interval than the manifest allows, it leaves the manager stopped, and the VMs run on.

Whatever can restart the manager can control it, so the supervisor is trusted as the manager
is. That is why it is not the initialiser, whose loader, validator and plan would then stay
loaded for as long as the board runs. Nothing restarts the supervisor.

**The kernel's answer is the record.** The capabilities in the manager's own slots
survive it. For each untyped among them the kernel says where the memory starts, how large it is
and where the next carve from it would start, its free index (`untyped_describe`).
`cnode_slot_occupied` tells the manager which of its slots it had already filled. seLe4n has both
since v0.38.25 (X17).

**The free index is not enough to tell a held block from a free one.** It is 0 if nothing was ever carved.
Revoking a block and deleting all that was carved from it leaves the index as it was, and only
the next carve starts at 0 again. So a block that came back to the reserve looks as if it were in
use. By steps 2 and 4 below it would count as a failed check, and VMs would stop for nothing. MM6.5
settles this before anything is built on it.

1. **Read.** The manager asks about each of its slots. Only these calls are made.
2. **Mark.** An untyped from which something was carved is marked held, and any other free. The
   manager need not find out which ones were divided: how a divided block is marked does not
   matter. All of them count, the free ones too, so that a lost capability does not go
   unnoticed.
3. **Check and build.** Cada's `from_all_blocks` (Y14) takes all the untypeds of one reserve,
   divided ones too. It accepts them exactly when some tree over the roots has these blocks, each
   of them once. The tree it builds has exactly those blocks, so it is the tree the manager
   lost. A list that lacks a divided block is refused, although its leaves cover the roots;
   `from_blocks` (Y9), which takes the leaves alone, cannot see that. The blocks may come in
   any order, and the tree's own memory is enough. The check is that the list forms a tree, not that it is true: which
   blocks are held is the kernel's answer alone. Cada gives the manager one `Block` for each
   held leaf, and the manager keeps no other for the same memory.
4. **Count.** Every untyped has one id and one slot, and a VM's own come from its row in the
   manifest or its template. What is left of the allotment is the reserve's. Which VM holds a block
   follows from the slot of its capability, because each VM's untypeds are kept in slots of
   their own. A held leaf in no VM's slots is a divided block that lost both its halves, so it
   counts as a failed check. A held block is taken as not yet revoked: to revoke it again does no harm.
5. **Go on.** A VM that was only partly built, or partly returned, is destroyed as MM6.1
   says.

**If the check fails,** that reserve starts again: the manager revokes and resets its
roots, and the VMs in it stop. Other reserves are not touched. The rule of §4.7 holds here as well:
no memory that a device may write is reset before its backend has let go of it.

**Isolation does not rest on this.** The kernel refuses to carve bytes that are carved already,
whatever tree the manager planned from. A slot with the wrong VM's block in it costs a VM its life
and gives nobody its memory, which is what the manager's row in the threat model allows. So no
theorem about isolation may have the rebuild, or a correct tree, as a premise.

## 5. The rows

Columns and sizes are the WS-VM plan's.

### MM1 — Decisions and gates

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM1.1 | D18, D19 and D20 recorded; the repository rules, threat model and WS-VM rows follow them | — | no document states the superseded rule | S |
| MM1.2 | Allocation gate: no Odo library or program refers to Rust's allocation symbols, read from the symbol table of the target build (`scripts/check_no_allocation.py`) | — | a planted `extern crate alloc` with a `Vec` fails | S |
| MM1.3 | Dependency gate (D19): accept Cada's named kernel-independent crates and Lake library, at one commit across Cargo and Lake, and nothing they would bring with them | Y1 | planted cases fail: another Cada crate, two commits, a transitive dependency | M |

### MM2 — Grants, specified (`Odo.Spec`)

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM2.1 | Pin Cada's specifications and restate in `tests/TheoremSurface.lean` each theorem Odo cites | MM1.3 | a weakened upstream theorem fails Odo's build | S |
| MM2.2 | `Odo.Spec.Grant`: reserves, demands as vectors, and the plan, commit and abort steps over a block tree per reserve | MM2.1 | total; every refusal is named | M |
| MM2.3 | Safety: grants are disjoint across domains; bytes, ids and slots are conserved, those of divided blocks included; a step's result depends only on its own reserve; an aborted step changes nothing; admission is exact | MM2.2 | `grants_disjoint`, `reserve_conserved`, `grantResult_local`, `abort_unchanged`; `ask_accepts_iff`: a demand is refused only when it has to be, whatever is granted; `split_has_room`: no split is asked for without two ids and two slots left | M |
| MM2.4 | Return: a block is granted again only after its revoke and reset committed, and returning everything restores the reserve | MM2.3 | `regrant_after_reset`, `returnAll_restores` | M |
| MM2.5 | The demand of a VM: frames, tables, objects and slots from its manifest row, in `Odo.System` against seLe4n's own constants | MM2.2, and seLe4n's vCPU and stage-2 objects (WS-VZ), whose sizes are part of the demand | `vmDemand_covers`: no kernel call in the VM's plan is refused for want of memory, ids or slots | M |
| MM2.6 | The two libraries in one proof (D21): a theorem in `Odo.System` that takes a grant state reached by any run of the block tree and concludes that the seLe4n untypeds at two domains' blocks have disjoint regions, in seLe4n's own terms | MM2.4, Y7 | `grantedUntypeds_disjoint`; its proof applies Cada's theorem and mentions no Odo copy of the block tree | M |

### MM3 — Grants at boot

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM3.1 | The manifest states each domain's reserve, and `wellFormed` gains one conjunct per resource, each with a named refusal | MM2.5, VM11.2 | a negative manifest for each conjunct (VM11.10) | M |
| MM3.2 | Placement in the validator, from Cada's `place` | MM3.1, Y3 | `placement_complete`: a manifest is refused for memory only when no placement exists | M |
| MM3.3 | The plan core emits the split, retype and map calls in batches at the kernel's fan-out limit, and pre-sizes every slot table. The capability of a block lies in the slot that the block's number names (Y13) | MM3.2, Y13, VM11.4 | the call count equals the bound of MM2.5 | M |
| MM3.4 | Refinement: running the plan on seLe4n's model yields the granted untypeds and no others | MM3.3, VM11.5, Y6 | `bootGrants_refine`, cited by T5 | L |

### MM4 — Slot pools in components

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM4.1 | The pool in the runtime: storage given at start, owned slots, checked handles | Y2, VM10.1 | compile-fail tests for a double release and a copied slot; a stale handle is refused; a component that restarts refuses every handle issued before | M |
| MM4.2 | The capability slot table (VM10.2) stands on it | MM4.1, VM10.2 | VM10.2's acceptance holds; no second free-slot search exists in the tree | S |
| MM4.3 | Request tables sized from the negotiated queue, one per client; a descriptor head already in flight is refused before a slot is taken; when a client VM goes away, or resets its device, its table is emptied in place. Slots that stand for buffers a device may still write are found with Cada's `next_used` and closed, and the backend's driver calls `reuse` for each once the device has finished with it (§4.7); any other table is emptied with `release_all` | MM4.1, VM15.2 | `requestPool_never_exhausted` for queues within the manifest's bound while no slot is closed, from Cada's `take_never_refuses` and Odo's own bound on the requests in flight; a handle issued before the client went away is refused; with a test device that finishes late, a closed slot is not taken before its `reuse`; by type, a ticket cannot be given to `reuse` | M |
| MM4.4 | Contents: a slot is initialised when taken, and a buffer that held one client's data is never handed to another | MM4.3 | by type: a pool's storage names its client | S |
| MM4.5 | The hot path, audited: the exit loop and the queue loop link no grant, heap or allocation symbol, and not the pool's `take_run`, `release_all` or `next_used`. One call of `next_used` passes over 64 free slots in a step, and still reads up to one word for each 64 slots of the pool and one for each retired slot that it passes, so it stays off this path | MM4.3, VM15.7 | a gate over the linked call graph, tested with a planted call | M |

### MM5 — The region heap

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM5.1 | The consumers, listed: each setup or control object whose size is not bounded well by a constant, with its measured sizes. Candidates: the device-tree builder, manager templates, diagnostics | VM12.9 | a decision record: build it, or close MM5 with fixed capacities | S |
| MM5.2 | The region: granted and mapped at start with a guard page on each side, sized in the manifest, bookkeeping outside it | MM5.1, MM3.3, Y4 | an access one byte past either end faults and stops only that component | M |
| MM5.3 | The heap handed to setup and control code by reference | MM5.2, MM4.5 | compile-fail test: the exit loop cannot name the heap; MM4.5's gate still passes | M |
| MM5.4 | Refusal: every control operation that allocates undoes itself on exhaustion | MM5.3 | a failure injected at each allocation leaves the VM running and the heap's live bytes unchanged | M |

### MM6 — Return and reuse at run time

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM6.1 | Destroy returns the VM's grants: revoke, reset, commit, one bounded step at a time, resumable by the manager, also by one that has restarted (MM6.5). A pool that a device may write is reset only after its backend has let go of it (§4.7). A block's number names the slot of its capability (Y13), so no table maps one to the other | MM3.4, Y13, MM4.3, VM18.6 | a stop at any step resumes to the same final state; no reset of a pool comes before its backend's answer | M |
| MM6.2 | Refinement of the return against seLe4n's revoke and reset | MM6.1 | `returnedGrant_unreachable`, used by `destroyedVm_unreachable` | L |
| MM6.3 | Templates draw from their own reserve. Cada's `fits` and `most_splits` answer `ask` in the code that runs, and `plan_cheapest` answers `next`, before the first kernel call and with other VMs' blocks already granted | MM6.2, Y12, VM18.8 | `managerPreservesConfinement` covers grants; the code admits exactly what `ask` admits (`fits_eq`, `mostSplits_eq`) and takes the steps that `next` names (`planCheapest_eq`) | M |
| MM6.4 | Soak: create, run and destroy at mixed sizes. Between VMs the manager makes the merges that Cada's `plan_merge` names, one kernel call each | MM6.3, VM18.10 | bytes, ids, slots and the largest free order all return to their boot values | M |
| MM6.5 | The manager restarts (§4.8): the supervisor starts it again, at most as often as the manifest allows. The manager reads its untypeds from the kernel, rebuilds each reserve with Cada's `from_all_blocks`, and goes on. A reserve that is refused is revoked and starts fresh | MM6.4, Y14, X13, X17 | `rebuild_restores`: from the untypeds of a reserve that Odo's calls can reach, the rebuild gives that reserve's tree and grants; `rebuild_reads`: it changes no kernel object unless the check fails; MM6.4's soak with the manager killed at every step, in which no running VM stops; the supervisor is a program of its own that links no loader, validator or plan; it stops at its limit; a planted lost, doubled and misplaced capability is refused; an audit over `vmIsolation` finds no use of the rebuild | L |

### MM7 — Budgets

| Row | Work | Needs | Done when | Size |
|---|---|---|---|---|
| MM7.1 | Measure pool take and release, one VM's create and destroy, and second-stage TLB misses, with VM19.1's harness | MM6.4, VM19.1 | recorded, beside the same operation written directly in Rust | M |
| MM7.2 | Act only on what MM7.1 shows is hot: batch size, pool width, refill ahead of demand, 1 GiB blocks (VM19.2) | MM7.1 | each change cites its measurement | M |
| MM7.3 | The numbers become gates with VM19.9 | MM7.2 | a planted regression fails | S |

## 6. What the plan needs from outside

Cada has delivered every need asked of it, Y1 to Y4 and Y7 to Y14, and the commit this plan
names has them all. Every statement it promises is in its `lean/CadaAudit/Surface.lean`.

| ID | Need | Where | Needed by |
|---|---|---|---|
| Y1 | A Lake library and `no_std` crates that depend on nothing but Lean's core and `Std`, with the specifications and theorem statements | Cada: the library `Cada`; `cada-pool`, `cada-tree`, `cada-heap` | MM1.3 |
| Y2 | The slot pool core, proved, with its Rust face, `take_run`, `release_all`, and giving a slot back in two steps: `close`, `reuse` and `next_used` | Cada: `Cada.Core.Pool`, `cada-pool` | MM4.1 |
| Y3 | The block tree core, with plan and commit, `place`, `fits`, `splits` and `plan_merge` | Cada: `Cada.Core.BlockTree`, `cada-tree` | MM3.2 |
| Y4 | The region heap as a composition of the two | Cada: `Cada.Core.Heap`, `cada-heap` | MM5.2 |
| Y5 | 2 MiB frames for guest and native mappings, cleared in bounded units | seLe4n WS-VZ, Odo VM6.11 to VM6.13 | VM12 |
| Y6 | Disjointness of untypeds at every nesting depth | seLe4n debt rows 24 and 27 | MM3.4 |
| Y7 | Theorems that Odo's isolation theorem can apply (D21): importable from Y1's library under seLe4n's exact Lean toolchain; covering every run of operations from the initial state, which `start_spec` and `exec_invariant` do together; in plain numbers (offset and order), so they join to seLe4n's untyped regions, with the owner of each block kept by Odo (MM2.2); with the refinement theorem that ties each to the compiled core exported beside it; and resting on `propext`, `Classical.choice` and `Quot.sound` alone | Cada: `Cada.BlockTree`, `Cada.Pool`, `Cada.Heap` and the refinement theorems of each core | MM2.6 |
| Y8 | A theorem that `most_divided` answers the specification's `Config.maxNodes`, so that the most blocks a tree can have are proved for the code that runs. The core computes it, for a started tree | Cada: `Cada.Core.BlockTree.mostDivided_eq`, `cada-tree` | MM3.3, which sizes slot tables by it |
| Y9 | `from_blocks`: a tree built from the list of its leaves, each held or free. It accepts a list exactly when the blocks are aligned, inside the roots, no smaller than the smallest block, pairwise disjoint and cover the roots. The tree has exactly those blocks, and the leaves of any reachable tree give that tree back. Delivered in v0.15.1 as `fromBlocks_accepts_iff`, `fromBlocks_spec` and `fromBlocks_leaves`, and for the core as `rebuild_eq` and `rebuild_restores` | Cada: `Cada.BlockTree`, `cada-tree` | none now: MM6.5 uses Y14 |
| Y10 | The pool's name inside the proved core: a call by name and handle is refused unless the name is the pool's, and no call changes the name. Delivered in v0.15.0 as `other_name_stale` and `named_run_eq`; `odo-pool` uses it | Cada: `Cada.Core.Pool`, `cada-pool` | MM4.4, whose tables of two clients must refuse each other's tickets |
| Y11 | The sizes of a pool, a tree and a heap as `const` functions, so that a program without an allocator sizes its memory by Cada's own answer. Delivered in v0.15.0 as `words`; `odo-pool` sizes its memory by the pool's | Cada: `cada-pool`, `cada-tree`, `cada-heap` | MM3.3 and MM5.2 |
| Y12 | `most_splits`: a number of splits that is always enough for a demand that fits, and the exact one when no merge is needed. `plan_cheapest`: the next step on the way with the fewest merges, which keeps nothing between two steps, so it can stand where `plan` does. Delivered in v0.19.2 as `mostSplits_le`, `splitsLeft_le`, `enough_driveCheapest`, `fits_driveCheapest` and `cheapest_stays`, and for the core as `mostSplits_eq` and `planCheapest_eq` | Cada: `Cada.BlockTree`, `cada-tree` | the grant specification (MM2.2, MM2.3) uses both; MM6.3 |
| Y13 | A number for every block that a tree over given roots can have, divided or not: no two share one, and the numbers have no gaps. It depends on the roots and the smallest block alone. Delivered in v0.19.2 as `number_inj`, `number_lt`, `number_onto` and `number_halves`, and for the core as `number_eq` | Cada: `Cada.BlockTree`, `cada-tree` | MM3.3, MM6.1 |
| Y14 | `from_all_blocks`: a tree built from the list of all its blocks, divided ones too, which refuses a list that lacks one. Delivered in v0.19.2 as `fromAllBlocks_accepts_iff`, `fromAllBlocks_spec` and `fromAllBlocks_blocks`, and for the core as `rebuildBlocks_eq` and `rebuildBlocks_restores` | Cada: `Cada.BlockTree`, `cada-tree` | MM6.5 |

The capability slot table (VM10.2) was written before Cada's pool, over a fixed
array of its own, and MM4.2 replaces that.

## 7. Where the phases sit in WS-VM

| Phase | Lands |
|---|---|
| MM1, MM2 | beside VM2 and VM3; MM1.3 onward since Y1 exists |
| MM3 | with VM11 |
| MM4 | MM4.1 and MM4.2 with VM10; the rest with VM15 |
| MM5 | after VM12 and MM4 |
| MM6 | with VM18 |
| MM7 | with VM19 |

MM3 and MM4.1 to MM4.2 may run side by side, as VM10 and VM11 rows of
different components. Everything else is in sequence.

## 8. Alternatives refused

| Alternative | Why not |
|---|---|
| One heap that owns all the board's memory | Its owner could reach every guest, which ends the rule that a compromised monitor is one compromised VM. Its refusals and timing join all VMs. A heap proof covers neither |
| The general-purpose allocator Cada had until its 0.5.0, in each monitor | Far more code to trust than Odo uses, and its Lean model was separate from the Rust that ran |
| Only fixed arrays, no allocator | Right for fixed VMs, and it is what MM3 amounts to when no VM is created at run time. It cannot reuse a destroyed VM's memory for a different size |
| Cache colouring in the block tree | Colours need 4 KiB placement, which gives up 2 MiB blocks. Cache timing stays a documented channel (D14) until the board is measured |
| A lock-free pool shared by threads | D9 already gives shared state one owner |

## 9. Risks

| Risk | Answer |
|---|---|
| Lean cores cost too much per call on the I/O path | `take_many` takes a batch in one call; VM2.8 decides the form before a pool is built |
| 2 MiB frames move the kernel work earlier | without them no guest reaches 256 MiB (G1), so the work is not avoidable, only misplaced |
| Power-of-two blocks waste memory | a guest's RAM is a list of blocks, not one block, so 768 MiB costs 512 + 256 MiB; the waste is below one 2 MiB block per region |
| The vector demand is wrong after a kernel change | MM2.5 is a theorem over the pinned kernel's constants, so a bump that breaks it fails the build |
