-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Spec
import Odo.GuestMem.Spec
import Odo.Spec.MemoryMap

/-!
# The virtio-mmio transport: specification

The register window through which a guest's driver finds a virtio device, agrees
features with it and gives it queues (Virtual I/O Device 1.2, sections 2.1,
3.1 and 4.2; the modern interface, version 2).

**The order.**  A driver brings a device up one step at a time: it
acknowledges the device, says it can drive it, agrees features, and starts it.
`Phase` is how far it has got.  A write to the status register does one of four
things: it resets the device, repeats the present status, takes the next step,
or gives up (`FAILED`).  Any other value is refused and changes nothing.

**What is checked.**  Features are agreed only if the driver took nothing that
was not offered and everything that is required.  A queue is enabled only if its
size is a power of two within the device's limit and its three areas are
aligned and lie in RAM.  A refusal shows as the bit the driver set reading back
as zero, which the standard tells it to check.

**Which memory.**  A confined device, the usual kind, reaches one pool of the guest's
RAM and nothing else.  `Device.confined` makes it say so, by the feature that has a driver
ask where a device's buffers may be, and `Device.reach` has its queues checked against
the pool.

**What a device still holds.**  A device that runs may touch its queues until it says
that it has let go of them.  So a reset of a running device, or the end of one of its
queues, shows as finished only then: until it has let go the status register reads as
`DEVICE_NEEDS_RESET`, not 0, and `QueueReady` as 1.  `zero_is_let_go` is the point of it.

**What is absent.**  The legacy interface, shared memory regions and the reset
of a single queue: their registers are reserved.
-/

namespace Odo.Spec.VirtioTransport

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem (Region)
open Odo.Spec.MemoryMap

/-- How far a driver has brought the device up. -/
inductive Phase where
  /-- Reset. -/
  | reset
  /-- `ACKNOWLEDGE`: the guest has noticed the device. -/
  | acknowledged
  /-- `DRIVER`: it knows how to drive it. -/
  | driver
  /-- `FEATURES_OK`: features are agreed, and queues may be set up. -/
  | agreed
  /-- `DRIVER_OK`: the device runs. -/
  | live
  deriving DecidableEq, Repr

/-- The status bits of a phase. -/
def Phase.bits : Phase → Nat
  | .reset => 0
  | .acknowledged => 1
  | .driver => 3
  | .agreed => 11
  | .live => 15

/-- The step after a phase. -/
def Phase.next : Phase → Option Phase
  | .reset => some .acknowledged
  | .acknowledged => some .driver
  | .driver => some .agreed
  | .agreed => some .live
  | .live => none

/-- What the monitor fixes about a device. -/
structure Device where
  /-- `DeviceID`: the kind of device. -/
  id : Nat
  /-- `VendorID`. -/
  vendor : Nat
  /-- The features offered, one bit each. -/
  offered : Nat
  /-- The features a driver must take; `VERSION_1`, bit 32, is always one. -/
  required : Nat
  /-- The largest size of each queue. -/
  limits : List Nat
  deriving DecidableEq, Repr

/-- The feature that has a driver keep to the memory a device can reach,
`VIRTIO_F_ACCESS_PLATFORM`. -/
def accessPlatform : Nat := 2 ^ 33

/-- The device as one confined to a pool: it offers and requires `accessPlatform`. -/
def Device.confined (d : Device) : Device :=
  { d with offered := d.offered ||| accessPlatform, required := d.required ||| accessPlatform }

/-- The memory in which a device's queues must lie: its pool if it is confined to one,
and the guest's map if it is not. -/
def reach (guest : Map) : Option Region → Map
  | some pool => [⟨pool, .ram⟩]
  | none => guest

/-- One queue as the driver describes it. -/
structure Queue where
  /-- How many descriptors. -/
  size : Nat
  /-- The descriptor table. -/
  descriptors : Nat
  /-- The available ring, which the driver writes. -/
  available : Nat
  /-- The used ring, which the device writes. -/
  used : Nat
  /-- Whether it is enabled. -/
  ready : Bool
  deriving DecidableEq, Repr

/-- A queue after reset. -/
def Queue.reset : Queue := ⟨0, 0, 0, 0, false⟩

/-- The transport's state. -/
structure State where
  /-- How far the driver has got. -/
  phase : Phase
  /-- The driver gave up. -/
  failed : Bool
  /-- The device cannot go on until it is reset. -/
  needsReset : Bool
  /-- The device was reset while it ran and has not yet let go of its queues. -/
  releasing : Bool
  /-- Which half of the offered features is read. -/
  offeredSelect : Nat
  /-- Which half of the taken features is written. -/
  takenSelect : Nat
  /-- The features the driver took. -/
  taken : Nat
  /-- Which queue the queue registers mean. -/
  queueSelect : Nat
  /-- Every queue. -/
  queues : List Queue
  /-- `InterruptStatus`: bit 0, a buffer was used; bit 1, the configuration
  changed. -/
  interrupt : Nat
  /-- `ConfigGeneration`, a 32-bit number that wraps. -/
  generation : Nat
  deriving DecidableEq, Repr

/-- The state after reset.  The generation goes on, as the standard allows. -/
def State.reset (d : Device) (generation : Nat) (releasing : Bool := false) : State where
  phase := .reset
  failed := false
  needsReset := false
  releasing := releasing
  offeredSelect := 0
  takenSelect := 0
  taken := 0
  queueSelect := 0
  queues := d.limits.map fun _ => .reset
  interrupt := 0
  generation := generation

/-- The status register.  A reset that waits for the device reads as `DEVICE_NEEDS_RESET`. -/
def State.status (s : State) : Nat :=
  s.phase.bits + (if s.needsReset || s.releasing then 64 else 0) + (if s.failed then 128 else 0)

/-- What the monitor does after a write. -/
inductive Effect where
  /-- Nothing. -/
  | none
  /-- Tell the device it was reset.  It was not running, so it holds no queue. -/
  | reset
  /-- Tell the device it was reset; it must let go of every queue and then say so
  (`State.released`).  The driver's write waits for that. -/
  | release
  /-- Tell the device nothing: it is letting go already.  The driver's write waits for that
  too. -/
  | wait
  /-- Tell the device it may start. -/
  | start
  /-- Tell the device there are buffers in this queue. -/
  | notify (queue : Nat)
  /-- Tell the device to let go of this queue and then say so (`State.stopped`).  The
  driver's write waits for that. -/
  | stop (queue : Nat)
  deriving DecidableEq, Repr

/-- Whether the features taken are ones the device can run with. -/
def Device.accepts (d : Device) (taken : Nat) : Bool :=
  taken &&& d.offered == taken && (d.required &&& taken == d.required && taken.testBit 32)

/-! ## The status register -/

/-- A step the driver takes.  Agreeing features is the one the device may
refuse. -/
def advance (d : Device) (s : State) (p : Phase) : State × Effect :=
  match p with
  | .agreed => if d.accepts s.taken then ({ s with phase := .agreed }, .none) else (s, .none)
  | .live => ({ s with phase := .live }, .start)
  | p => ({ s with phase := p }, .none)

/-- The driver's bits of a status value: the low byte, without `NEEDS_RESET`
(bit 6), which is the device's. -/
def driverBits (value : Nat) : Nat := value % 64 + value / 128 % 2 * 128

/-- What the device is told of a reset.  It is asked to let go once, so that its answer
to one reset is never taken for the answer to a later one. -/
def State.resetEffect (s : State) : Effect :=
  if s.releasing then .wait else if s.phase = .live then .release else .reset

/-- A write to the status register. -/
def writeStatus (d : Device) (s : State) (value : Nat) : State × Effect :=
  if value % 256 = 0 then
    (State.reset d s.generation (s.releasing || s.phase == .live), s.resetEffect)
  else if driverBits value = s.phase.bits + 128 then ({ s with failed := true }, .none)
  else if s.failed || s.needsReset || s.releasing then (s, .none)
  else match s.phase.next with
    | some p => if driverBits value = p.bits then advance d s p else (s, .none)
    | none => (s, .none)

/-! ## Queues -/

/-- A queue's three areas: the address, alignment and length of its descriptor table,
its available ring and its used ring. -/
def Queue.areas (q : Queue) : List (Nat × Nat × Nat) :=
  [(q.descriptors, 16, 16 * q.size), (q.available, 2, 6 + 2 * q.size),
    (q.used, 4, 6 + 8 * q.size)]

/-- Whether an aligned area lies in RAM. -/
def inRam (m : Map) : Nat × Nat × Nat → Bool
  | (base, align, length) => base % align == 0 && decide (base < wordLimit) &&
      (resolveRam m ⟨UInt64.ofNat base⟩ length).toOption.isSome

/-- Whether the device can use a queue: its size is a power of two within the
limit, and its three areas are aligned and in RAM. -/
def Queue.valid (m : Map) (limit : Nat) (q : Queue) : Bool :=
  decide (0 < q.size) && decide (q.size ≤ limit) && q.size &&& (q.size - 1) == 0 &&
    q.areas.all (inRam m)

/-- Changes the selected queue, which must exist, be off, and be offered between
the agreement of features and the start. -/
def setQueue (s : State) (f : Queue → Queue) : State :=
  match s.queues[s.queueSelect]? with
  | none => s
  | some q =>
    if s.phase = .agreed ∧ q.ready = false then
      { s with queues := s.queues.set s.queueSelect (f q) }
    else s

/-- Enables or disables the selected queue.  One that the device was told of stays enabled
until the device has let go of it. -/
def setReady (m : Map) (d : Device) (s : State) (on : Bool) : State :=
  match s.queues[s.queueSelect]?, d.limits[s.queueSelect]? with
  | some q, some limit =>
    if on then
      if s.phase = .agreed ∧ q.valid m limit then
        { s with queues := s.queues.set s.queueSelect { q with ready := true } }
      else s
    else if s.phase = .live then s
    else { s with queues := s.queues.set s.queueSelect { q with ready := false } }
  | _, _ => s

/-- What the device is told of a write to `QueueReady`. -/
def readyEffect (s : State) (on : Bool) : Effect :=
  match s.queues[s.queueSelect]? with
  | some q => if on = false ∧ s.phase = .live ∧ q.ready then .stop s.queueSelect else .none
  | none => .none

/-- Replaces one 32-bit half of a 64-bit value. -/
def setHalf (old : Nat) (high : Bool) (value : Nat) : Nat :=
  if high then old % 2 ^ 32 + 2 ^ 32 * (value % 2 ^ 32)
  else old / 2 ^ 32 * 2 ^ 32 + value % 2 ^ 32

/-! ## The register window -/

/-- Reads a register below `0x100`.  The configuration space above it is the
device's. -/
def read (d : Device) (s : State) (offset : Nat) (width : Width) : Nat :=
  if width ≠ .word then 0
  else match offset with
    | 0x000 => 0x74726976
    | 0x004 => 2
    | 0x008 => d.id
    | 0x00c => d.vendor
    | 0x010 => if s.offeredSelect < 2 then d.offered / 2 ^ (32 * s.offeredSelect) % 2 ^ 32 else 0
    | 0x034 => d.limits[s.queueSelect]?.getD 0
    | 0x044 => match s.queues[s.queueSelect]? with
      | some q => q.ready.toNat
      | none => 0
    | 0x060 => s.interrupt
    | 0x070 => s.status
    -- A shared memory region that is not there has every length bit set.
    | 0x0b0 | 0x0b4 | 0x0b8 | 0x0bc => 0xffffffff
    | 0x0fc => s.generation % 2 ^ 32
    | _ => 0

/-- Writes a register below `0x100`. -/
def write (m : Map) (d : Device) (s : State) (offset : Nat) (width : Width) (value : Nat) :
    State × Effect :=
  if width ≠ .word then (s, .none)
  else match offset with
    | 0x014 => ({ s with offeredSelect := value % 2 ^ 32 }, .none)
    | 0x020 =>
      if s.phase = .driver ∧ s.takenSelect < 2 then
        ({ s with taken := setHalf s.taken (s.takenSelect == 1) value }, .none)
      else (s, .none)
    | 0x024 => ({ s with takenSelect := value % 2 ^ 32 }, .none)
    | 0x030 => ({ s with queueSelect := value % 2 ^ 32 }, .none)
    | 0x038 => (setQueue s fun q => { q with size := value % 2 ^ 32 }, .none)
    | 0x044 => (setReady m d s (value % 2 == 1), readyEffect s (value % 2 == 1))
    | 0x050 =>
      match s.queues[value % 2 ^ 32]? with
      | some q =>
        if s.phase = .live ∧ s.needsReset = false ∧ q.ready then (s, .notify (value % 2 ^ 32))
        else (s, .none)
      | none => (s, .none)
    | 0x064 => ({ s with interrupt := s.interrupt ^^^ (s.interrupt &&& value) }, .none)
    | 0x070 => writeStatus d s value
    | 0x080 => (setQueue s fun q => { q with descriptors := setHalf q.descriptors false value },
      .none)
    | 0x084 => (setQueue s fun q => { q with descriptors := setHalf q.descriptors true value },
      .none)
    | 0x090 => (setQueue s fun q => { q with available := setHalf q.available false value }, .none)
    | 0x094 => (setQueue s fun q => { q with available := setHalf q.available true value }, .none)
    | 0x0a0 => (setQueue s fun q => { q with used := setHalf q.used false value }, .none)
    | 0x0a4 => (setQueue s fun q => { q with used := setHalf q.used true value }, .none)
    | _ => (s, .none)

/-! ## What the device does -/

/-- The device used a buffer. -/
def State.usedBuffer (s : State) : State := { s with interrupt := s.interrupt ||| 1 }

/-- The device's configuration changed. -/
def State.configurationChanged (s : State) : State :=
  { s with interrupt := s.interrupt ||| 2, generation := (s.generation + 1) % 2 ^ 32 }

/-- The device cannot go on.  A running driver is told by an interrupt. -/
def State.broken (s : State) : State :=
  { s with
    needsReset := true
    interrupt := if s.phase = .live then s.interrupt ||| 2 else s.interrupt }

/-- The device has let go of every queue, as a reset asked. -/
def State.released (s : State) : State := { s with releasing := false }

/-- The device has let go of one queue, as the driver asked. -/
def State.stopped (s : State) (queue : Nat) : State :=
  match s.queues[queue]? with
  | none => s
  | some q =>
    if s.phase = .live then { s with queues := s.queues.set queue { q with ready := false } }
    else s

/-- The device's interrupt line. -/
def State.line (s : State) : Bool := s.interrupt != 0

/-! ## What holds -/

/-- Whether features are agreed. -/
def Phase.pastAgreement : Phase → Bool
  | .agreed | .live => true
  | _ => false

/-- A write to the status register resets, stays, or takes the one next step:
no value takes a step out of order. -/
theorem writeStatus_in_order (d : Device) (s : State) (value : Nat) :
    (writeStatus d s value).1.phase = .reset ∨ (writeStatus d s value).1.phase = s.phase ∨
      s.phase.next = some (writeStatus d s value).1.phase := by
  unfold writeStatus
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inl rfl)
      · split
        · rename_i p hp
          split
          · unfold advance
            split
            · split
              · exact .inr (.inr hp)
              · exact .inr (.inl rfl)
            · exact .inr (.inr hp)
            · exact .inr (.inr hp)
          · exact .inr (.inl rfl)
        · exact .inr (.inl rfl)

/-- What every reachable state keeps: past the agreement the features are
acceptable, a queue is enabled only past it, and an enabled queue is one the
device can use. -/
structure WellFormed (m : Map) (d : Device) (s : State) : Prop where
  /-- Agreed features are acceptable. -/
  features : s.phase.pastAgreement = true → d.accepts s.taken = true
  /-- No queue is enabled before features are agreed. -/
  early : s.phase.pastAgreement = false → ∀ q ∈ s.queues, q.ready = false
  /-- An enabled queue was checked against its limit. -/
  queues : ∀ (i : Nat) (q : Queue), s.queues[i]? = some q → q.ready = true →
    ∃ limit, d.limits[i]? = some limit ∧ q.valid m limit = true
  /-- No step is taken before the device has let go. -/
  waits : s.releasing = true → s.phase = .reset

/-- The state after reset is well formed. -/
theorem reset_wellFormed (m : Map) (d : Device) (generation : Nat) (releasing : Bool := false) :
    WellFormed m d (State.reset d generation releasing) := by
  have off : ∀ q ∈ (State.reset d generation releasing).queues, q.ready = false := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  exact ⟨(fun h => nomatch h), fun _ => off, fun i q hq hr =>
    absurd ((off q (List.mem_of_getElem? hq)).symm.trans hr) (by decide), fun _ => rfl⟩

/-- Writing the selected queue's description keeps the state well formed,
because the queue stays off. -/
theorem setQueue_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    {f : Queue → Queue} (hf : ∀ q, (f q).ready = q.ready) : WellFormed m d (setQueue s f) := by
  unfold setQueue
  split
  · exact wf
  · rename_i q hq
    split
    · rename_i h
      have hoff : (f q).ready = false := (hf q).trans h.2
      refine ⟨wf.features, fun he => ?_, fun i q' hi hr => ?_, wf.waits⟩
      · rw [h.1] at he; cases he
      · rw [List.getElem?_set] at hi
        split at hi
        · split at hi
          · cases hi; rw [hoff] at hr; cases hr
          · cases hi
        · exact wf.queues i q' hi hr
    · exact wf

/-- Turning a queue off keeps the state well formed. -/
theorem off_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s) (i : Nat)
    (q : Queue) :
    WellFormed m d { s with queues := s.queues.set i { q with ready := false } } := by
  refine ⟨wf.features, fun he q' hq' => ?_, fun j q' hj hr => ?_, wf.waits⟩
  · rcases List.mem_or_eq_of_mem_set hq' with h | rfl
    · exact wf.early he q' h
    · rfl
  · rw [List.getElem?_set] at hj
    split at hj
    · split at hj
      · cases hj; cases hr
      · cases hj
    · exact wf.queues j q' hj hr

/-- Enabling a queue checks it. -/
theorem setReady_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (on : Bool) : WellFormed m d (setReady m d s on) := by
  unfold setReady
  split
  · rename_i q limit hq hl
    have hvalid : ∀ b, { q with ready := b }.valid m limit = q.valid m limit := fun _ => rfl
    split
    · split
      · rename_i h
        refine ⟨wf.features, fun he => ?_, fun i q' hi hr => ?_, wf.waits⟩
        · rw [h.1] at he; cases he
        · rw [List.getElem?_set] at hi
          split at hi
          · rename_i heq
            split at hi
            · cases hi
              exact ⟨limit, heq ▸ hl, (hvalid true).trans h.2⟩
            · cases hi
          · exact wf.queues i q' hi hr
      · exact wf
    · split
      · exact wf
      · exact off_wellFormed wf _ q
  · exact wf

/-- So does what the device says of its queues. -/
theorem released_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s) :
    WellFormed m d s.released := ⟨wf.features, wf.early, wf.queues, (fun h => nomatch h)⟩

/-- And of one of them. -/
theorem stopped_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (queue : Nat) : WellFormed m d (s.stopped queue) := by
  unfold State.stopped
  split
  · exact wf
  · rename_i q _
    split
    · exact off_wellFormed wf queue q
    · exact wf

/-- So does a write to the status register. -/
theorem writeStatus_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (value : Nat) : WellFormed m d (writeStatus d s value).1 := by
  unfold writeStatus
  split
  · exact reset_wellFormed m d s.generation _
  · split
    · exact ⟨wf.features, wf.early, wf.queues, wf.waits⟩
    · split
      · exact wf
      · rename_i hstuck
        have hw : ∀ {p : Phase}, s.releasing = true → p = .reset := fun h => by
          simp [h] at hstuck
        split
        · rename_i p hp
          split
          · unfold advance
            split
            · split
              · rename_i ha
                exact ⟨fun _ => ha, (fun h => nomatch h), wf.queues, hw⟩
              · exact wf
            · have hs : s.phase = .agreed := by
                revert hp; cases s.phase <;> simp [Phase.next]
              exact ⟨fun _ => wf.features (by rw [hs]; rfl), (fun h => nomatch h), wf.queues, hw⟩
            · rename_i hna hnl
              have hs : s.phase.pastAgreement = false := by
                revert hp hna hnl; cases s.phase <;> simp [Phase.next, Phase.pastAgreement] <;>
                  (intro h; subst h; simp)
              have hp' : p.pastAgreement = false := by
                revert hna hnl; cases p <;> simp [Phase.pastAgreement]
              exact ⟨fun h => absurd (hp'.symm.trans h) (by decide), fun _ => wf.early hs,
                wf.queues, hw⟩
          · exact wf
        · exact wf

/-- No write a driver makes, to any register with any value, breaks the state. -/
theorem write_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (offset : Nat) (width : Width) (value : Nat) :
    WellFormed m d (write m d s offset width value).1 := by
  unfold write
  split
  · exact wf
  · split <;> first
      | exact wf
      | exact ⟨wf.features, wf.early, wf.queues, wf.waits⟩
      | exact writeStatus_wellFormed wf value
      | exact setReady_wellFormed wf _
      | exact setQueue_wellFormed wf fun _ => rfl
      | skip
    · split
      · rename_i h
        refine ⟨fun hp => ?_, wf.early, wf.queues, wf.waits⟩
        simp only [h.1] at hp; cases hp
      · exact wf
    · split
      · split <;> exact wf
      · exact wf

/-- The device hears of a queue only while it runs and the queue is enabled. -/
theorem notify_only_live {m : Map} {d : Device} {s : State} {offset : Nat} {width : Width}
    {value i : Nat} (h : (write m d s offset width value).2 = .notify i) :
    s.phase = .live ∧ ∃ q, s.queues[i]? = some q ∧ q.ready = true := by
  unfold write at h
  split at h
  · cases h
  · split at h <;> try (first | cases h; done)
    · split at h <;> cases h
    · simp only [readyEffect] at h
      repeat' split at h
      all_goals cases h
    · split at h
      · rename_i q hq
        split at h
        · rename_i hc
          cases h
          exact ⟨hc.1, q, hq, hc.2.2⟩
        · cases h
      · cases h
    · unfold writeStatus advance State.resetEffect at h
      repeat' split at h
      all_goals cases h

/-- Past the agreement of features, the driver of a confined device keeps to the memory
that the device can reach. -/
theorem confined_agrees {m : Map} {d : Device} {s : State} (wf : WellFormed m d.confined s)
    (h : s.phase.pastAgreement = true) : s.taken.testBit 33 = true := by
  have ha := wf.features h
  simp only [Device.accepts, Bool.and_eq_true, beq_iff_eq] at ha
  have hb := congrArg (Nat.testBit · 33) ha.2.1
  have hr : d.confined.required.testBit 33 = true := by
    simp [Device.confined, accessPlatform, Nat.testBit_or, Nat.testBit_two_pow_self (n := 33)]
  simpa only [Nat.testBit_and, hr, Bool.true_and] using hb

/-- Every area of a queue that a confined device can use lies in its pool. -/
theorem valid_in_pool {guest : Map} {pool : Region} (hp : pool.endAddr < wordLimit)
    {limit : Nat} {q : Queue} (h : q.valid (reach guest (some pool)) limit = true) :
    ∀ a ∈ q.areas, a.1 % a.2.1 = 0 ∧ pool.base.toNat ≤ a.1 ∧
      a.1 + a.2.2 ≤ pool.endAddr := by
  intro (base, align, length) ha
  have wf : MemoryMap.WellFormed (reach guest (some pool)) :=
    ⟨by simpa [reach] using hp, List.pairwise_singleton _ _⟩
  simp only [Queue.valid, Bool.and_eq_true, List.all_eq_true] at h
  have hr := h.2 _ ha
  simp only [inRam, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨hal, hlt⟩, hr⟩ := hr
  cases hx : resolveRam (reach guest (some pool)) ⟨UInt64.ofNat base⟩ length with
  | error r => rw [hx] at hr; cases hr
  | ok p =>
    obtain ⟨e, he, _, hoff, hle, _⟩ := resolveRam_in_bounds wf hx
    obtain rfl : e = ⟨pool, .ram⟩ := by
      have := List.mem_of_getElem? he
      simpa [reach] using this
    have hb : (⟨UInt64.ofNat base⟩ : Ipa).toNat = base := UInt64.toNat_ofNat_of_lt' hlt
    rw [hb] at hoff
    simp only at hoff hle
    exact ⟨hal, by simp only; omega, by simp only [Region.endAddr]; omega⟩

/-! ## What the device holds -/

/-- The queues that a device may still touch. -/
abbrev Held := Nat → Bool

/-- What it holds after it is told something, in the state that follows: from its start,
every queue that is enabled. -/
def Held.told (held : Held) (s : State) : Effect → Held
  | .start => fun i => (s.queues[i]?.map Queue.ready).getD false
  | _ => held

/-- What it holds once it says that it has let go of one queue. -/
def Held.without (held : Held) (queue : Nat) : Held := fun i => held i && i != queue

/-- The registers own up to every queue that the device holds. -/
def Shows (s : State) (held : Held) : Prop :=
  ∀ i, held i = true → s.releasing = true ∨
    (s.phase = .live ∧ ∃ q, s.queues[i]? = some q ∧ q.ready = true)

/-- No write hides a queue that the device holds. -/
theorem write_shows {m : Map} {d : Device} {s : State} {held : Held} (h : Shows s held)
    (offset : Nat) (width : Width) (value : Nat) :
    let r := write m d s offset width value
    Shows r.1 (held.told r.1 r.2) := by
  have keep : ∀ s' : State, s'.releasing = s.releasing → s'.phase = s.phase →
      (s.phase = .live → s'.queues = s.queues) → Shows s' held := by
    intro s' h1 h2 h3 i hi
    rcases h i hi with hr | ⟨hp, hq⟩
    · exact .inl (h1.trans hr)
    · exact .inr ⟨h2.trans hp, by rw [h3 hp]; exact hq⟩
  have quiet : ∀ f, Shows (setQueue s f) held := by
    intro f
    unfold setQueue
    split
    · exact h
    · split
      · rename_i hc
        exact keep _ rfl rfl fun hp => absurd (hc.1.symm.trans hp) (by decide)
      · exact h
  unfold write
  split
  · exact h
  · split <;> first
      | exact h
      | exact quiet _
      | exact keep _ rfl rfl fun _ => rfl
      | skip
    · split
      · exact keep _ rfl rfl fun _ => rfl
      · exact h
    · have hs : Shows (setReady m d s (value % 2 == 1)) held := by
        unfold setReady
        split
        · split
          · split
            · rename_i hc
              exact keep _ rfl rfl fun hp => absurd (hc.1.symm.trans hp) (by decide)
            · exact h
          · split
            · exact h
            · rename_i hn
              exact keep _ rfl rfl fun hp => absurd hp hn
        · exact h
      simp only [readyEffect]
      split
      · split <;> exact hs
      · exact hs
    · split
      · split <;> exact h
      · exact h
    · unfold writeStatus
      split
      · have hr : Shows (State.reset d s.generation (s.releasing || s.phase == .live)) held := by
          intro i hi
          rcases h i hi with hr | ⟨hp, _⟩
          · exact .inl (by simp [State.reset, hr])
          · exact .inl (by simp [State.reset, hp])
        unfold State.resetEffect
        split
        · exact hr
        · split <;> exact hr
      · split
        · exact keep _ rfl rfl fun _ => rfl
        · split
          · exact h
          · rename_i hstuck
            have hoff : s.releasing = false := by
              cases hr : s.releasing
              · rfl
              · simp [hr] at hstuck
            split
            · rename_i p hp
              have hne : s.phase ≠ .live := by rintro hl; rw [hl] at hp; cases hp
              have none_held : ∀ i, held i = true → False := fun i hi =>
                (h i hi).elim (fun hr => by rw [hoff] at hr; cases hr) fun hl => hne hl.1
              split
              · unfold advance
                split
                · split <;> exact fun i hi => (none_held i hi).elim
                · intro r i hi
                  refine .inr ⟨rfl, ?_⟩
                  simp only [Held.told, r] at hi
                  cases hq : s.queues[i]? with
                  | none => rw [hq] at hi; cases hi
                  | some q => rw [hq] at hi; exact ⟨q, rfl, hi⟩
                · exact fun i hi => (none_held i hi).elim
              · exact h
            · exact h

/-- What the device says leaves nothing hidden, if it says so only once it is true. -/
theorem released_shows (s : State) : Shows s.released fun _ => false := by
  intro _ h; cases h

/-- And of one queue. -/
theorem stopped_shows {s : State} {held : Held} (h : Shows s held) (queue : Nat) :
    Shows (s.stopped queue) (held.without queue) := by
  intro i hi
  simp only [Held.without, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
  unfold State.stopped
  split
  · exact h i hi.1
  · split
    · rcases h i hi.1 with hr | ⟨hp, hq⟩
      · exact .inl hr
      · exact .inr ⟨hp, by simpa only [List.getElem?_set_ne (Ne.symm hi.2)] using hq⟩
    · exact h i hi.1

/-- **A finished reset is finished.**  If the status register reads 0, the device holds no
queue, so its driver may use the memory again. -/
theorem zero_is_let_go {s : State} {held : Held} (h : Shows s held) (hz : s.status = 0) (i : Nat) :
    held i = false := by
  cases hi : held i
  · rfl
  · rcases h i hi with hr | ⟨hp, _⟩
    · simp [State.status, hr] at hz
    · simp [State.status, hp, Phase.bits] at hz

/-- And so for one queue, once `QueueReady` reads 0 and no reset waits. -/
theorem off_is_let_go {s : State} {held : Held} (h : Shows s held) (hr : s.releasing = false)
    {i : Nat} {q : Queue} (hq : s.queues[i]? = some q) (hoff : q.ready = false) :
    held i = false := by
  cases hi : held i
  · rfl
  · rcases h i hi with hr' | ⟨_, q', hq', hon⟩
    · rw [hr] at hr'; cases hr'
    · rw [hq] at hq'; cases hq'; rw [hoff] at hon; cases hon

end Odo.Spec.VirtioTransport
