-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode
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

**What is absent.**  The legacy interface, shared memory regions and the reset
of a single queue: their registers are reserved.
-/

namespace Odo.Spec.VirtioTransport

open Odo.Spec.Decode (Width)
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
def State.reset (d : Device) (generation : Nat) : State where
  phase := .reset
  failed := false
  needsReset := false
  offeredSelect := 0
  takenSelect := 0
  taken := 0
  queueSelect := 0
  queues := d.limits.map fun _ => .reset
  interrupt := 0
  generation := generation

/-- The status register. -/
def State.status (s : State) : Nat :=
  s.phase.bits + (if s.needsReset then 64 else 0) + (if s.failed then 128 else 0)

/-- What the monitor does after a write. -/
inductive Effect where
  /-- Nothing. -/
  | none
  /-- Tell the device it was reset; it must let go of every queue. -/
  | reset
  /-- Tell the device it may start. -/
  | start
  /-- Tell the device there are buffers in this queue. -/
  | notify (queue : Nat)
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

/-- A write to the status register. -/
def writeStatus (d : Device) (s : State) (value : Nat) : State × Effect :=
  if value % 256 = 0 then (State.reset d s.generation, .reset)
  else if driverBits value = s.phase.bits + 128 then ({ s with failed := true }, .none)
  else if s.failed || s.needsReset then (s, .none)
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

/-- Enables or disables the selected queue. -/
def setReady (m : Map) (d : Device) (s : State) (on : Bool) : State :=
  match s.queues[s.queueSelect]?, d.limits[s.queueSelect]? with
  | some q, some limit =>
    if on then
      if s.phase = .agreed ∧ q.valid m limit then
        { s with queues := s.queues.set s.queueSelect { q with ready := true } }
      else s
    else { s with queues := s.queues.set s.queueSelect { q with ready := false } }
  | _, _ => s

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
    | 0x044 => (setReady m d s (value % 2 == 1), .none)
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

/-- The state after reset is well formed. -/
theorem reset_wellFormed (m : Map) (d : Device) (generation : Nat) :
    WellFormed m d (State.reset d generation) := by
  have off : ∀ q ∈ (State.reset d generation).queues, q.ready = false := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  exact ⟨(fun h => nomatch h), fun _ => off, fun i q hq hr =>
    absurd ((off q (List.mem_of_getElem? hq)).symm.trans hr) (by decide)⟩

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
      refine ⟨wf.features, fun he => ?_, fun i q' hi hr => ?_⟩
      · rw [h.1] at he; cases he
      · rw [List.getElem?_set] at hi
        split at hi
        · split at hi
          · cases hi; rw [hoff] at hr; cases hr
          · cases hi
        · exact wf.queues i q' hi hr
    · exact wf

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
        refine ⟨wf.features, fun he => ?_, fun i q' hi hr => ?_⟩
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
    · refine ⟨wf.features, fun he q' hq' => ?_, fun i q' hi hr => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hq' with h | rfl
        · exact wf.early he q' h
        · rfl
      · rw [List.getElem?_set] at hi
        split at hi
        · split at hi
          · cases hi; cases hr
          · cases hi
        · exact wf.queues i q' hi hr
  · exact wf

/-- So does a write to the status register. -/
theorem writeStatus_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (value : Nat) : WellFormed m d (writeStatus d s value).1 := by
  unfold writeStatus
  split
  · exact reset_wellFormed m d s.generation
  · split
    · exact ⟨wf.features, wf.early, wf.queues⟩
    · split
      · exact wf
      · split
        · rename_i p hp
          split
          · unfold advance
            split
            · split
              · rename_i ha
                exact ⟨fun _ => ha, (fun h => nomatch h), wf.queues⟩
              · exact wf
            · have hs : s.phase = .agreed := by
                revert hp; cases s.phase <;> simp [Phase.next]
              exact ⟨fun _ => wf.features (by rw [hs]; rfl), (fun h => nomatch h), wf.queues⟩
            · rename_i hna hnl
              have hs : s.phase.pastAgreement = false := by
                revert hp hna hnl; cases s.phase <;> simp [Phase.next, Phase.pastAgreement] <;>
                  (intro h; subst h; simp)
              have hp' : p.pastAgreement = false := by
                revert hna hnl; cases p <;> simp [Phase.pastAgreement]
              exact ⟨fun h => absurd (hp'.symm.trans h) (by decide), fun _ => wf.early hs,
                wf.queues⟩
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
      | exact ⟨wf.features, wf.early, wf.queues⟩
      | exact writeStatus_wellFormed wf value
      | exact setReady_wellFormed wf _
      | exact setQueue_wellFormed wf fun _ => rfl
      | skip
    · split
      · rename_i h
        refine ⟨fun hp => ?_, wf.early, wf.queues⟩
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
    · split at h
      · rename_i q hq
        split at h
        · rename_i hc
          cases h
          exact ⟨hc.1, q, hq, hc.2.2⟩
        · cases h
      · cases h
    · unfold writeStatus advance at h
      repeat' split at h
      all_goals cases h

end Odo.Spec.VirtioTransport
