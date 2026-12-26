-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Core.VirtioTransport
import Odo.Refinement.MemoryMap
import Odo.Spec.VirtioTransport

/-!
# The virtio-mmio transport: the core meets its specification

`Words` is what the face keeps, and its functions are the calls the face makes.
`wordsOf` gives the words that stand for a state of the specification.
`transport_eq_spec` covers any run of a driver's writes and of the device's own
events: every effect, every register and the interrupt line are the specification's.
-/

namespace Odo.Refinement.VirtioTransport

open Odo.Spec.VirtioTransport
open Odo.Spec.Decode (Width)
open Odo.Spec.MemoryMap (Ordered resolveRam)
open Odo.Refinement.MemoryMap (Line mapOf ask buffer_eq_spec)

/-! ## What the face keeps -/

/-- What the face keeps of a queue. -/
structure Slot where
  /-- Its size, and 1 in the high half if it is enabled. -/
  shape : UInt64
  /-- The descriptor table. -/
  descriptors : UInt64
  /-- The available ring. -/
  available : UInt64
  /-- The used ring. -/
  used : UInt64
  deriving DecidableEq

/-- What the face keeps of a device, in the order the core's places give. -/
structure Words where
  /-- The status register, and `InterruptStatus` above it. -/
  status : UInt64
  /-- Which half of the offered features is read, and which of the taken is written. -/
  halves : UInt64
  /-- The selected queue and the generation. -/
  turn : UInt64
  /-- The features taken. -/
  taken : UInt64
  /-- Every queue. -/
  queues : List Slot
  deriving DecidableEq

/-- What the monitor fixes about a device, as the face keeps it. -/
structure Fixed where
  /-- The device's kind, and its vendor in the high half. -/
  identity : UInt64
  /-- The features offered. -/
  offered : UInt64
  /-- The features required. -/
  required : UInt64
  /-- The largest size of each queue. -/
  limits : List UInt32

/-- The device that the face's words describe. -/
def Fixed.device (f : Fixed) : Device where
  id := f.identity.toNat % 2 ^ 32
  vendor := f.identity.toNat / 2 ^ 32
  offered := f.offered.toNat
  required := f.required.toNat
  limits := f.limits.map UInt32.toNat

/-- The words of a queue. -/
def slotOf (q : Queue) : Slot where
  shape := .ofNat (q.size + 2 ^ 32 * q.ready.toNat)
  descriptors := .ofNat q.descriptors
  available := .ofNat q.available
  used := .ofNat q.used

/-- The low byte of the status word: the status register, but with a bit of its own for a
reset that waits for the device. -/
def stored (s : State) : Nat :=
  s.phase.bits + (if s.needsReset then 64 else 0) + (if s.failed then 128 else 0) +
    (if s.releasing then 32 else 0)

/-- The words of a state. -/
def wordsOf (s : State) : Words where
  status := .ofNat (stored s + 256 * s.interrupt)
  halves := .ofNat (s.offeredSelect + 2 ^ 32 * s.takenSelect)
  turn := .ofNat (s.queueSelect + 2 ^ 32 * s.generation)
  taken := .ofNat s.taken
  queues := s.queues.map slotOf

/-! ## The calls the face makes -/

/-- The position in the table of queues that a word's low half gives. -/
def position (word : UInt64) : Nat := (word % 0x100000000).toNat

/-- The selected queue's shape and limit, or zeros. -/
def Words.selected (f : Fixed) (w : Words) : UInt64 × UInt64 :=
  ((w.queues[position w.turn]?.map Slot.shape).getD 0,
    (f.limits[position w.turn]?.map UInt32.toUInt64).getD 0)

/-- A read of a register. -/
def Words.read (f : Fixed) (w : Words) (offset : UInt64) (width : Width) : UInt64 :=
  Core.VirtioTransport.read offset (.ofNat width.bytes) w.status w.halves w.turn f.identity
    f.offered (w.selected f).2 (w.selected f).1

/-- Whether the device can use one of a queue's areas. -/
def usableArea (table : List Line) (which address shape limit : UInt64) : Bool :=
  let length := Core.VirtioTransport.area which address shape limit
  length != 0 &&
    (ask table address fun l =>
      Core.MemoryMap.buffer address l.base l.size l.use length).toOption.isSome

/-- Whether it can use all three. -/
def Slot.usable (table : List Line) (limit : UInt64) (q : Slot) : Bool :=
  usableArea table 0 q.descriptors q.shape limit && usableArea table 1 q.available q.shape limit &&
    usableArea table 2 q.used q.shape limit

/-- Changes the selected queue, if it exists. -/
def Words.change (w : Words) (g : Slot → Slot) : Words :=
  match w.queues[position w.turn]? with
  | none => w
  | some q => { w with queues := w.queues.set (position w.turn) (g q) }

/-- What the core's `write` makes of the word `old`. -/
def Words.put (w : Words) (offset value old shape : UInt64) : UInt64 :=
  Core.VirtioTransport.write offset value old w.status w.halves shape

/-- A write to a register. -/
def Words.write (table : List Line) (f : Fixed) (w : Words) (offset : UInt64) (width : Width)
    (value : UInt64) : Words × Effect :=
  let put := w.put offset value
  match (Core.VirtioTransport.place offset (.ofNat width.bytes)).toNat with
  | 0 => ({ w with status := put w.status 0 }, .none)
  | 1 => ({ w with halves := put w.halves 0 }, .none)
  | 2 => ({ w with turn := put w.turn 0 }, .none)
  | 3 => ({ w with taken := put w.taken 0 }, .none)
  | 4 => (w.change fun q => { q with shape := put q.shape q.shape }, .none)
  | 5 => (w.change fun q => { q with descriptors := put q.descriptors q.shape }, .none)
  | 6 => (w.change fun q => { q with available := put q.available q.shape }, .none)
  | 7 => (w.change fun q => { q with used := put q.used q.shape }, .none)
  | 8 =>
    let next := Core.VirtioTransport.status w.status value f.offered f.required w.taken
    let told := next / 0x10000
    if told = 0 then ({ w with status := next % 0x10000 }, .none)
    else if told = 2 then ({ w with status := next % 0x10000 }, .start)
    else (⟨next % 0x10000, 0, Core.VirtioTransport.reset w.turn, 0,
      w.queues.map fun _ => ⟨0, 0, 0, 0⟩⟩,
      if told = 1 then .reset else if told = 3 then .release else .wait)
  | 9 =>
    let usable := match w.queues[position w.turn]? with
      | some q => q.usable table (w.selected f).2
      | none => false
    (w.change fun q => { q with
      shape := Core.VirtioTransport.enable w.status value q.shape usable.toUInt64 },
      if Core.VirtioTransport.stops w.status value (w.selected f).1 = 1 then
        .stop (position w.turn) else .none)
  | 10 => match w.queues[position value]? with
    | some q =>
      (w, if Core.VirtioTransport.hears w.status q.shape = 1 then .notify (position value)
        else .none)
    | none => (w, .none)
  | _ => (w, .none)

/-- What happens to a device's transport. -/
inductive Event where
  /-- The driver writes a register. -/
  | write (offset : UInt64) (width : Width) (value : UInt64)
  /-- The device used a buffer. -/
  | usedBuffer
  /-- The device's configuration changed. -/
  | configurationChanged
  /-- The device cannot go on. -/
  | broken
  /-- The device has let go of every queue, as a reset asked. -/
  | released
  /-- The device has let go of one queue, as the driver asked. -/
  | stopped (queue : Nat)

/-- What the face does at an event. -/
def Words.step (table : List Line) (f : Fixed) (w : Words) : Event → Words × Effect
  | .write offset width value => w.write table f offset width value
  | .usedBuffer => ({ w with status := Core.VirtioTransport.signal w.status 0 }, .none)
  | .configurationChanged =>
    ({ w with
      status := Core.VirtioTransport.signal w.status 1
      turn := Core.VirtioTransport.renew w.turn }, .none)
  | .broken => ({ w with status := Core.VirtioTransport.signal w.status 2 }, .none)
  | .released => ({ w with status := Core.VirtioTransport.signal w.status 3 }, .none)
  | .stopped queue => match w.queues[queue]? with
    | some q => ({ w with queues := w.queues.set queue { q with
        shape := Core.VirtioTransport.stopped w.status q.shape } }, .none)
    | none => (w, .none)

/-- What the specification does at an event. -/
def specStep (table : List Line) (f : Fixed) (s : State) : Event → State × Effect
  | .write offset width value =>
    Spec.VirtioTransport.write (mapOf table) f.device s offset.toNat width value.toNat
  | .usedBuffer => (s.usedBuffer, .none)
  | .configurationChanged => (s.configurationChanged, .none)
  | .broken => (s.broken, .none)
  | .released => (s.released, .none)
  | .stopped queue => (s.stopped queue, .none)

/-- The interrupt line. -/
def Words.line (w : Words) : Bool := Core.VirtioTransport.line w.status == 1

/-- The words of a device that starts reset. -/
def Words.new (f : Fixed) : Words := ⟨0, 0, 0, 0, f.limits.map fun _ => ⟨0, 0, 0, 0⟩⟩

/-! ## States that words can hold -/

/-- A queue whose numbers fit its registers. -/
structure Queue.Fits (q : Queue) : Prop where
  /-- The size has 32 bits. -/
  size : q.size < 2 ^ 32
  /-- An address has 64. -/
  descriptors : q.descriptors < 2 ^ 64
  /-- An address has 64. -/
  available : q.available < 2 ^ 64
  /-- An address has 64. -/
  used : q.used < 2 ^ 64

/-- A state whose numbers fit their registers. -/
structure Fits (f : Fixed) (s : State) : Prop where
  /-- Two causes of an interrupt. -/
  interrupt : s.interrupt < 4
  /-- A selection has 32 bits. -/
  offeredSelect : s.offeredSelect < 2 ^ 32
  /-- A selection has 32 bits. -/
  takenSelect : s.takenSelect < 2 ^ 32
  /-- A selection has 32 bits. -/
  queueSelect : s.queueSelect < 2 ^ 32
  /-- So has the generation. -/
  generation : s.generation < 2 ^ 32
  /-- The features have 64. -/
  taken : s.taken < 2 ^ 64
  /-- There is a queue for each limit. -/
  count : s.queues.length = f.limits.length
  /-- Every queue fits. -/
  queues : ∀ q ∈ s.queues, Queue.Fits q

/-! ## Words and halves -/

private theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

private theorem ofNat_toNat {n : Nat} {x : UInt64} (h : x.toNat = n) : x = .ofNat n := by
  rw [← h, UInt64.ofNat_toNat]

private theorem low_eq (old : Nat) (h : old < 2 ^ 64) (value : UInt64) :
    Core.VirtioTransport.low (.ofNat old) value = .ofNat (setHalf old false value.toNat) := by
  apply ofNat_toNat
  have := value.toNat_lt
  simp only [Core.VirtioTransport.low, setHalf, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_div, UInt64.toNat_mod, toNat_ofNat h, UInt64.reduceToNat, Bool.false_eq_true,
    ite_false]
  omega

private theorem high_eq (old : Nat) (h : old < 2 ^ 64) (value : UInt64) :
    Core.VirtioTransport.high (.ofNat old) value = .ofNat (setHalf old true value.toNat) := by
  apply ofNat_toNat
  have := value.toNat_lt
  simp only [Core.VirtioTransport.high, setHalf, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_mod, toNat_ofNat h, UInt64.reduceToNat, ite_true]
  omega

private theorem setHalf_lt (old : Nat) (h : old < 2 ^ 64) (b : Bool) (v : Nat) :
    setHalf old b v < 2 ^ 64 := by
  cases b <;> simp only [setHalf, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem pair_low {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    UInt64.ofNat (a + 2 ^ 32 * b) % 0x100000000 = .ofNat a := by
  apply ofNat_toNat
  rw [UInt64.toNat_mod, toNat_ofNat (by omega)]
  simp only [UInt64.reduceToNat]; omega

private theorem pair_high {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    UInt64.ofNat (a + 2 ^ 32 * b) / 0x100000000 = .ofNat b := by
  apply ofNat_toNat
  rw [UInt64.toNat_div, toNat_ofNat (by omega)]
  simp only [UInt64.reduceToNat]; omega

private theorem pair_position {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    position (.ofNat (a + 2 ^ 32 * b)) = a := by
  rw [position, pair_low ha hb, toNat_ofNat (by omega)]

private theorem setLow_pair {a b : Nat} (ha : a < 2 ^ 32) (v : Nat) :
    setHalf (a + 2 ^ 32 * b) false v = v % 2 ^ 32 + 2 ^ 32 * b := by
  simp only [setHalf, Bool.false_eq_true, ite_false]; omega

private theorem setHigh_pair {a b : Nat} (ha : a < 2 ^ 32) (v : Nat) :
    setHalf (a + 2 ^ 32 * b) true v = a + 2 ^ 32 * (v % 2 ^ 32) := by
  simp only [setHalf, ite_true]; omega

private theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a = .ofNat b ↔ a = b :=
  ⟨fun h => by rw [← toNat_ofNat ha, h, toNat_ofNat hb], fun h => h ▸ rfl⟩

private theorem ready_iff {q : Queue} (h : Queue.Fits q) :
    0x100000000 ≤ (slotOf q).shape ↔ q.ready = true := by
  have := h.size
  have hr : q.ready.toNat < 2 := by cases q.ready <;> decide
  rw [slotOf, UInt64.le_iff_toNat_le, toNat_ofNat (by omega)]
  cases q.ready <;> simp <;> omega

/-! ## Queues -/

private theorem isSome_eq {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (a : Nat) {n : Nat} (hn : n < 2 ^ 64) :
    (ask table (.ofNat a) fun l =>
        Core.MemoryMap.buffer (.ofNat a) l.base l.size l.use (.ofNat n)).toOption.isSome =
      (resolveRam (mapOf table) ⟨.ofNat a⟩ n).toOption.isSome := by
  rw [buffer_eq_spec o hcap, toNat_ofNat hn]

/-- Whether a queue's size is one the device can use. -/
def sizeOk (size limit : Nat) : Bool :=
  decide (0 < size) && decide (size ≤ limit) && size &&& (size - 1) == 0

/-- The three lengths and alignments, by the core's numbers for the areas. -/
def extent (size : Nat) : Fin 3 → Nat × Nat
  | 0 => (16, 16 * size)
  | 1 => (2, 6 + 2 * size)
  | 2 => (4, 6 + 8 * size)

private theorem area_eq {size limit a r : Nat} (hs : size < 2 ^ 32) (hl : limit < 2 ^ 32)
    (hr : r < 2 ^ 32) (ha : a < 2 ^ 64) (i : Fin 3) :
    Core.VirtioTransport.area (.ofNat i) (.ofNat a) (.ofNat (size + 2 ^ 32 * r)) (.ofNat limit) =
      if sizeOk size limit && a % (extent size i).1 == 0 then .ofNat (extent size i).2 else 0 := by
  have h0 : (UInt64.ofNat size == 0) = decide (size = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ofNat_eq_iff (b := 0) (by omega) (by omega)
  have h1 : (decide (UInt64.ofNat limit < .ofNat size)) = decide (limit < size) := by
    rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, toNat_ofNat (by omega), toNat_ofNat (by omega)]
  have h2 : 0 < size → UInt64.ofNat size &&& (.ofNat size - 1) = .ofNat (size &&& (size - 1)) := by
    intro h
    apply ofNat_toNat
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le, toNat_ofNat (by omega)]
    · rfl
    · rw [UInt64.le_iff_toNat_le, toNat_ofNat (by omega)]; exact h
  have h3 : ∀ m : Nat, 0 < m → m < 2 ^ 64 →
      (UInt64.ofNat a % .ofNat m == 0) = (a % m == 0) := by
    intro m h hm
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod,
      toNat_ofNat ha, toNat_ofNat hm]
    rfl
  have h4 : ∀ m k : Nat, k + m * size < 2 ^ 64 →
      UInt64.ofNat k + .ofNat m * .ofNat size = .ofNat (k + m * size) := by
    intro m k h
    rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
  have and_lt : size &&& (size - 1) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  simp only [Core.VirtioTransport.area, pair_low hs hr, h0, h1, sizeOk]
  by_cases hz : size = 0
  · simp [hz]
  by_cases hlt : limit < size
  · simp [hlt, Nat.not_le.mpr hlt]
  have hp : (UInt64.ofNat size &&& (.ofNat size - 1) != 0) = (size &&& (size - 1) != 0) := by
    rw [h2 (by omega), Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    exact not_congr (ofNat_eq_iff (b := 0) and_lt (by omega))
  rw [hp]
  have h5 := h3 16 (by omega) (by omega)
  have h6 := h3 2 (by omega) (by omega)
  have h7 := h3 4 (by omega) (by omega)
  have h8 := h4 16 0 (by omega)
  have h9 := h4 2 6 (by omega)
  have h10 := h4 8 6 (by omega)
  simp only [Nat.zero_add] at h8
  by_cases hpow : size &&& (size - 1) = 0
  · have hk : (decide (0 < size) && decide (size ≤ limit) && size &&& (size - 1) == 0) = true := by
      simp [Nat.pos_of_ne_zero hz, Nat.not_lt.mp hlt, hpow]
    rw [ite_eq_right (by simp [hz, hlt, hpow])]
    simp only [hk, Bool.true_and]
    match i with
    | 0 =>
      have : UInt64.ofNat 0 + UInt64.ofNat 16 * UInt64.ofNat size = 16 * UInt64.ofNat size := by
        rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_add]; rfl
      rw [this] at h8
      change (if UInt64.ofNat a % UInt64.ofNat 16 == 0 then 16 * UInt64.ofNat size else 0) = _
      simp only [h5, h8]; rfl
    | 1 =>
      change (if UInt64.ofNat a % UInt64.ofNat 2 == 0 then
        UInt64.ofNat 6 + UInt64.ofNat 2 * UInt64.ofNat size else 0) = _
      simp only [h6, h9]; rfl
    | 2 =>
      change (if UInt64.ofNat a % UInt64.ofNat 4 == 0 then
        UInt64.ofNat 6 + UInt64.ofNat 8 * UInt64.ofNat size else 0) = _
      simp only [h7, h10]; rfl
  · simp [hz, hlt, hpow]

private theorem usableArea_eq {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {size limit a r : Nat} (hs : size < 2 ^ 32)
    (hl : limit < 2 ^ 32) (hr : r < 2 ^ 32) (ha : a < 2 ^ 64) (i : Fin 3) :
    usableArea table (.ofNat i) (.ofNat a) (.ofNat (size + 2 ^ 32 * r)) (.ofNat limit) =
      (sizeOk size limit && (a % (extent size i).1 == 0 && decide (a < wordLimit) &&
        (resolveRam (mapOf table) ⟨.ofNat a⟩ (extent size i).2).toOption.isSome)) := by
  have hn : (extent size i).2 < 2 ^ 64 := by
    match i with
    | 0 | 1 | 2 => simp only [extent]; omega
  have h0 : (extent size i).2 ≠ 0 ∨ sizeOk size limit = false := by
    by_cases hz : size = 0
    · right; simp [sizeOk, hz]
    · left
      match i with
      | 0 | 1 | 2 => simp only [extent]; omega
  simp only [usableArea, area_eq hs hl hr ha]
  rw [show decide (a < wordLimit) = true from decide_eq_true ha]
  cases hk : sizeOk size limit
  · simp
  · cases hm : a % (extent size i).1 == 0
    · simp
    · have hne : (UInt64.ofNat (extent size i).2 != 0) = true := by
        rw [bne_iff_ne]
        exact fun h => (h0.resolve_right (by simp [hk])) ((ofNat_eq_iff hn (by omega)).mp h)
      simp only [Bool.and_self, ite_true, hne, Bool.true_and]
      exact isSome_eq o hcap a hn

/-- The three areas are usable exactly when the specification's queue is valid. -/
theorem usable_eq {table : List Line} (o : Ordered (mapOf table)) (hcap : table.length < 65536)
    {q : Queue} (h : Queue.Fits q) {limit : Nat} (hl : limit < 2 ^ 32) :
    (slotOf q).usable table (.ofNat limit) = q.valid (mapOf table) limit := by
  have hr : q.ready.toNat < 2 ^ 32 := by cases q.ready <;> decide
  have h0 := usableArea_eq o hcap h.size hl hr h.descriptors 0
  have h1 := usableArea_eq o hcap h.size hl hr h.available 1
  have h2 := usableArea_eq o hcap h.size hl hr h.used 2
  simp only [extent] at h0 h1 h2
  simp only [Slot.usable, slotOf]
  rw [show (0 : UInt64) = .ofNat (0 : Fin 3) from rfl,
    show (1 : UInt64) = .ofNat (1 : Fin 3) from rfl,
    show (2 : UInt64) = .ofNat (2 : Fin 3) from rfl, h0, h1, h2]
  change _ = (sizeOk q.size limit && _)
  cases sizeOk q.size limit <;> simp [Queue.areas, inRam, Bool.and_assoc]

/-! ## The status word -/

/-- The status register's value and the interrupt causes of a state, in one word. -/
def statusWord (p : Phase) (needsReset failed releasing : Bool) (interrupt : Nat) : UInt64 :=
  .ofNat (p.bits + (if needsReset then 64 else 0) + (if failed then 128 else 0) +
    (if releasing then 32 else 0) + 256 * interrupt)

private theorem each_interrupt {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i < 4, P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3

private theorem signal_eq (p : Phase) (n f r : Bool) : ∀ i < 4,
    Core.VirtioTransport.signal (statusWord p n f r i) 0 = statusWord p n f r (i ||| 1) ∧
    Core.VirtioTransport.signal (statusWord p n f r i) 1 = statusWord p n f r (i ||| 2) ∧
    Core.VirtioTransport.signal (statusWord p n f r i) 2 =
      statusWord p true f r (if p = .live then i ||| 2 else i) ∧
    Core.VirtioTransport.signal (statusWord p n f r i) 3 = statusWord p n f false i ∧
    (Core.VirtioTransport.line (statusWord p n f r i) == 1) = (i != 0) := by
  apply each_interrupt <;> cases p <;> cases n <;> cases f <;> cases r <;> decide

private theorem and_three (value : UInt64) : value &&& 3 = .ofNat (value.toNat % 4) := by
  apply ofNat_toNat
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod value.toNat 2

private theorem acknowledge_eq (p : Phase) (n f r : Bool) (value : UInt64) : ∀ i < 4,
    let old := statusWord p n f r i
    old ^^^ (old &&& (value &&& 3) <<< 8) = statusWord p n f r (i ^^^ (i &&& value.toNat)) := by
  intro i hi
  have hv : i &&& value.toNat = i &&& (value.toNat % 4) := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow (j := 2)]
    by_cases hb : b < 2
    · simp [hb]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ b)))]; simp
  have hm : value.toNat % 4 < 4 := by omega
  rw [hv, and_three]
  clear hv
  revert hm
  generalize value.toNat % 4 = v
  revert v
  revert i
  apply each_interrupt <;> apply each_interrupt <;> cases p <;> cases n <;> cases f <;> cases r <;> decide

private theorem driverBits_eq (value : UInt64) :
    value &&& 0xbf = .ofNat (driverBits value.toNat) := by
  have h : ∀ b < 256, UInt64.ofNat b &&& 0xbf = .ofNat (driverBits b) := by decide +kernel
  have h1 : value &&& 0xbf = (value &&& 0xff) &&& 0xbf := by rw [UInt64.and_assoc]; rfl
  have h2 : value &&& 0xff = .ofNat (value.toNat % 256) := by
    apply ofNat_toNat
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod value.toNat 8
  rw [h1, h2, h _ (Nat.mod_lt _ (by decide))]
  congr 1
  simp only [driverBits]; omega

private theorem lowByte_eq (value : UInt64) :
    (value &&& 0xff == 0) = decide (value.toNat % 256 = 0) := by
  have h2 : (value &&& 0xff).toNat = value.toNat % 256 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod value.toNat 8
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, h2]
  rfl

private theorem accepts_eq (f : Fixed) (taken : UInt64) :
    (taken &&& f.offered == taken && f.required &&& taken == f.required &&
      taken &&& 0x100000000 != 0) = f.device.accepts taken.toNat := by
  have hb : (taken &&& 0x100000000 != 0) = taken.toNat.testBit 32 := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    change ¬taken.toNat &&& 2 ^ 32 = 0 ↔ _
    constructor
    · intro h
      cases ht : taken.toNat.testBit 32
      · refine absurd (Nat.eq_of_testBit_eq fun b => ?_) h
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hb : 32 = b
        · rw [← hb, ht]; rfl
        · simp [hb]
      · rfl
    · intro h h0
      have := congrArg (Nat.testBit · 32) h0
      simp only [Nat.testBit_and, Nat.testBit_two_pow_self, h] at this
      exact absurd this (by decide)
  have he : ∀ a b c : UInt64, (a &&& b == c) = (a.toNat &&& b.toNat == c.toNat) := by
    intro a b c
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
  rw [hb, he, he, Device.accepts, Bool.and_assoc]
  rfl

/-- The word that the core's `status` gives for a state and what the device is told. -/
def statusAnswer (p : Phase) (n f r : Bool) (i : Nat) : Effect → UInt64
  | .start => statusWord p n f r i + 0x20000
  | _ => statusWord p n f r i

private theorem statusWord_parts (p : Phase) (n f r : Bool) : ∀ i < 4,
    statusWord p n f r i &&& 15 = .ofNat p.bits ∧ (statusWord p n f r i &&& 0xe0 != 0) =
        (f || n || r) ∧
      statusWord p n f r i ||| 128 = statusWord p n true r i ∧
      (p = .reset ∨ p = .acknowledged → statusWord p n f r i + .ofNat p.bits + 1 =
        statusWord (p.next.getD p) n f r i) ∧
      (p = .driver → statusWord p n f r i + 8 = statusWord .agreed n f r i) ∧
      (p = .agreed → statusWord p n f r i + 0x20004 = statusWord .live n f r i + 0x20000) := by
  apply each_interrupt <;> cases p <;> cases n <;> cases f <;> cases r <;> decide

/-- The word that it gives for a reset. -/
def resetAnswer (s : State) : UInt64 :=
  if s.releasing then 0x40020 else if s.phase = .live then 0x30020 else 0x10000

private theorem resetAnswer_eq (f : Fixed) (s : State) (taken value : UInt64)
    (hi : s.interrupt < 4) (hz : value.toNat % 256 = 0) :
    Core.VirtioTransport.status (statusWord s.phase s.needsReset s.failed s.releasing s.interrupt)
      value f.offered f.required taken = resetAnswer s := by
  have h : ∀ p n f r, ∀ i < 4, (statusWord p n f r i &&& 0x20 != 0) = r ∧
      (statusWord p n f r i &&& 15 == 15) = decide (p = .live) := by
    intro p n f r
    apply each_interrupt <;> cases p <;> cases n <;> cases f <;> cases r <;> decide
  obtain ⟨h1, h2⟩ := h s.phase s.needsReset s.failed s.releasing s.interrupt hi
  simp only [Core.VirtioTransport.status, lowByte_eq, hz, h1, h2, resetAnswer, decide_true,
    ite_true, decide_eq_true_eq]

private theorem writeStatus_eq (d : Device) (f : Fixed) (hd : d = f.device) (s : State)
    (taken value : UInt64) (ht : s.taken = taken.toNat) (hi : s.interrupt < 4)
    (hz : value.toNat % 256 ≠ 0) :
    let r := writeStatus d s value.toNat
    Core.VirtioTransport.status (statusWord s.phase s.needsReset s.failed s.releasing s.interrupt) value
        f.offered f.required taken =
      statusAnswer r.1.phase r.1.needsReset r.1.failed r.1.releasing r.1.interrupt r.2 := by
  subst hd
  obtain ⟨p, fl, n, r, os, ts, tk, qs, q, i, g⟩ := s
  simp only at ht hi
  subst ht
  have hlt : driverBits value.toNat < 256 := by simp only [driverBits]; omega
  have hk : ∀ k < 256, (value &&& 0xbf == .ofNat k) = decide (driverBits value.toNat = k) := by
    intro k hk
    rw [driverBits_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ofNat_eq_iff (by omega) (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := statusWord_parts p n fl r i hi
  have k1 := hk 1 (by decide)
  have k3 := hk 3 (by decide)
  have k11 := hk 11 (by decide)
  have k15 := hk 15 (by decide)
  have kf := hk (p.bits + 128) (by cases p <;> decide)
  simp only [Core.VirtioTransport.status, lowByte_eq, writeStatus, accepts_eq, h1, h2, h3]
  rw [ite_eq_right (by simpa using hz), ite_eq_right hz,
    show (UInt64.ofNat p.bits + 128) = .ofNat (p.bits + 128) by rw [UInt64.ofNat_add]; rfl]
  simp only [kf]
  by_cases hf : driverBits value.toNat = p.bits + 128
  · simp [hf, statusAnswer]
  rw [ite_eq_right (by simpa using hf), ite_eq_right hf]
  cases hs : (fl || n || r)
  · simp only [Bool.false_eq_true, ite_false]
    cases p
    · have := h4 (.inl rfl)
      simp only [Phase.bits, Phase.next, Option.getD_some] at this ⊢
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
      simp only [show (2 * UInt64.ofNat 0 + 1) = .ofNat 1 from rfl, k1]
      by_cases h : driverBits value.toNat = 1 <;> simp [h, advance, statusAnswer] <;> exact this
    · have := h4 (.inr rfl)
      simp only [Phase.bits, Phase.next, Option.getD_some] at this ⊢
      simp only [show (2 * UInt64.ofNat 1 + 1) = .ofNat 3 from rfl, k3]
      by_cases h : driverBits value.toNat = 3 <;> simp [h, advance, statusAnswer] <;> exact this
    · have := h5 rfl
      simp only [Phase.bits, Phase.next]
      simp only [show (11 : UInt64) = .ofNat 11 from rfl, k11]
      by_cases h : driverBits value.toNat = 11 <;>
        cases ha : f.device.accepts taken.toNat <;> simp [h, ha, advance, statusAnswer] <;>
        exact this
    · have := h6 rfl
      simp only [Phase.bits, Phase.next]
      simp only [show (15 : UInt64) = .ofNat 15 from rfl, k15]
      by_cases h : driverBits value.toNat = 15 <;> simp [h, advance, statusAnswer] <;> exact this
    · simp [Phase.bits, Phase.next, statusAnswer]
  · simp [statusAnswer]

/-! ## Writes -/

private theorem status_low {s : State} {f : Fixed} (h : Fits f s) :
    (wordsOf s).status &&& 15 = .ofNat s.phase.bits :=
  (statusWord_parts s.phase s.needsReset s.failed s.releasing s.interrupt h.interrupt).1

private theorem bits_eq (p q : Phase) :
    (UInt64.ofNat p.bits == .ofNat q.bits) = decide (p = q) := by
  cases p <;> cases q <;> decide

private theorem slot_at {s : State} {f : Fixed} (h : Fits f s) :
    position (wordsOf s).turn = s.queueSelect ∧
      (wordsOf s).queues[s.queueSelect]? = s.queues[s.queueSelect]?.map slotOf :=
  ⟨pair_position h.queueSelect h.generation, List.getElem?_map ..⟩

private theorem limit_at {s : State} {f : Fixed} (h : Fits f s) :
    ((wordsOf s).selected f).2 = .ofNat (f.device.limits[s.queueSelect]?.getD 0) := by
  simp only [Words.selected, (slot_at h).1, Fixed.device, List.getElem?_map]
  cases f.limits[s.queueSelect]? with
  | none => rfl
  | some l => exact (UInt64.ofNat_toNat (x := l.toUInt64)).symm

private theorem limit_lt (f : Fixed) (i : Nat) : f.device.limits[i]?.getD 0 < 2 ^ 32 := by
  simp only [Fixed.device, List.getElem?_map]
  cases f.limits[i]? with
  | none => decide
  | some l => exact l.toNat_lt

/-- A write to a queue's description, where the driver may make one. -/
private theorem put_eq {s : State} {f : Fixed} (h : Fits f s) {q : Queue} (hq : Queue.Fits q)
    (offset value old : UInt64) (b : Bool)
    (ho : b = false ∧ (offset = 0x38 ∨ offset = 0x80 ∨ offset = 0x90 ∨ offset = 0xa0) ∨
      b = true ∧ (offset = 0x84 ∨ offset = 0x94 ∨ offset = 0xa4)) :
    (wordsOf s).put offset value old (slotOf q).shape =
      if s.phase = .agreed ∧ q.ready = false then
        (if b then Core.VirtioTransport.high old value else Core.VirtioTransport.low old value)
      else old := by
  have hs : ((wordsOf s).status &&& 15 != 11) = !decide (s.phase = .agreed) := by
    rw [status_low h, bne, show (11 : UInt64) = .ofNat Phase.agreed.bits from rfl, bits_eq]
  have hr : decide (0x100000000 ≤ (slotOf q).shape) = q.ready := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ready_iff hq
  have : (wordsOf s).put offset value old (slotOf q).shape =
      if (wordsOf s).status &&& 15 != 11 || 0x100000000 ≤ (slotOf q).shape then old
      else if b then Core.VirtioTransport.high old value
      else Core.VirtioTransport.low old value := by
    rcases ho with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
      simp (decide := true) [Words.put, Core.VirtioTransport.write]
  rw [this, hs, hr]
  by_cases hp : s.phase = .agreed <;> cases q.ready <;> simp [hp]

/-- Changing the selected queue's words changes the queue. -/
private theorem change_eq {s : State} {f : Fixed} (h : Fits f s) {g : Slot → Slot}
    {k : Queue → Queue} (hg : ∀ q, s.queues[s.queueSelect]? = some q → Queue.Fits q →
      g (slotOf q) = slotOf (k q) ∧ Queue.Fits (k q)) :
    let s' := match s.queues[s.queueSelect]? with
      | none => s
      | some q => { s with queues := s.queues.set s.queueSelect (k q) }
    (wordsOf s).change g = wordsOf s' ∧ Fits f s' := by
  simp only [Words.change, (slot_at h).1, (slot_at h).2]
  cases hq : s.queues[s.queueSelect]? with
  | none => exact ⟨rfl, h⟩
  | some q =>
    obtain ⟨he, hf⟩ := hg q hq (h.queues q (List.mem_of_getElem? hq))
    simp only [Option.map_some, he]
    refine ⟨?_, h.interrupt, h.offeredSelect, h.takenSelect, h.queueSelect, h.generation, h.taken,
      ?_, fun q' hm => ?_⟩
    · simp only [wordsOf, List.map_set]; rfl
    · rw [List.length_set]; exact h.count
    · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact h.queues q' hm
      · exact hf

private theorem set_same {α : Type} {l : List α} {i : Nat} {q : α} (h : l[i]? = some q) :
    l.set i q = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · next hi =>
    subst hi
    split
    · exact h.symm
    · next hl => exact (List.getElem?_eq_none (Nat.le_of_not_lt hl)).symm
  · rfl

private theorem setQueue_as (s : State) (k : Queue → Queue) :
    setQueue s k = match s.queues[s.queueSelect]? with
      | none => s
      | some q =>
        let q := if s.phase = .agreed ∧ q.ready = false then k q else q
        { s with queues := s.queues.set s.queueSelect q } := by
  unfold setQueue
  cases hq : s.queues[s.queueSelect]? with
  | none => rfl
  | some q =>
    simp only
    split
    · rfl
    · rw [set_same hq]

/-- A write to one of the queue registers. -/
private theorem queue_eq {s : State} {f : Fixed} (h : Fits f s) (g : Slot → Slot)
    (k : Queue → Queue)
    (hg : ∀ q, Queue.Fits q → g (slotOf q) =
        slotOf (if s.phase = .agreed ∧ q.ready = false then k q else q))
    (hk : ∀ q, Queue.Fits q → Queue.Fits (k q)) :
    (wordsOf s).change g = wordsOf (setQueue s k) ∧ Fits f (setQueue s k) := by
  rw [setQueue_as]
  refine change_eq h fun q _ hq => ⟨hg q hq, ?_⟩
  split
  · exact hk q hq
  · exact hq

/-- Enabling or disabling the selected queue. -/
private theorem enable_eq {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {s : State} {f : Fixed} (h : Fits f s) (value : UInt64) :
    let usable := match (wordsOf s).queues[position (wordsOf s).turn]? with
      | some q => q.usable table ((wordsOf s).selected f).2
      | none => false
    let s' := setReady (mapOf table) f.device s (value.toNat % 2 == 1)
    let shape (q : Slot) :=
      Core.VirtioTransport.enable (wordsOf s).status value q.shape usable.toUInt64
    (wordsOf s).change (fun q => { q with shape := shape q }) = wordsOf s' ∧ Fits f s' := by
  have hready : setReady (mapOf table) f.device s (value.toNat % 2 == 1) =
      match s.queues[s.queueSelect]? with
      | none => s
      | some q =>
        let q := if value.toNat % 2 = 1 then
            if s.phase = .agreed ∧
                q.valid (mapOf table) (f.device.limits[s.queueSelect]?.getD 0) then
              { q with ready := true }
            else q
          else if s.phase = .live then q
          else { q with ready := false }
        { s with queues := s.queues.set s.queueSelect q } := by
    unfold setReady
    cases hq : s.queues[s.queueSelect]? with
    | none => rfl
    | some q =>
      have : s.queueSelect < f.device.limits.length := by
        rw [Fixed.device, List.length_map, ← h.count]
        exact (List.getElem?_eq_some_iff.mp hq).1
      rw [List.getElem?_eq_getElem this]
      simp only [beq_iff_eq, Option.getD_some]
      split
      · split
        · rfl
        · rw [set_same hq]
      · split
        · rw [set_same hq]
        · rfl
  simp only [hready]
  refine change_eq h fun q hq hf => ?_
  have hr : q.ready.toNat < 2 ^ 32 := by cases q.ready <;> decide
  have hv : (value &&& 1 == 0) = !decide (value.toNat % 2 = 1) := by
    have : (value &&& 1).toNat = value.toNat % 2 := by
      rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod value.toNat 1
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, this]
    simp
  have ha : ((wordsOf s).status &&& 15 == 11) = decide (s.phase = .agreed) := by
    rw [status_low h, show (11 : UInt64) = .ofNat Phase.agreed.bits from rfl, bits_eq]
  have hl : ((wordsOf s).status &&& 15 == 15) = decide (s.phase = .live) := by
    rw [status_low h, show (15 : UInt64) = .ofNat Phase.live.bits from rfl, bits_eq]
  have hu : (slotOf q).usable table ((wordsOf s).selected f).2 =
      q.valid (mapOf table) (f.device.limits[s.queueSelect]?.getD 0) := by
    rw [limit_at h]; exact usable_eq o hcap hf (limit_lt f _)
  have hoff : (slotOf q).shape % 0x100000000 = .ofNat q.size := pair_low hf.size hr
  have hon : (slotOf q).shape % 0x100000000 + 0x100000000 = .ofNat (q.size + 2 ^ 32 * 1) := by
    rw [hoff, UInt64.ofNat_add]; rfl
  simp only [(slot_at h).1, (slot_at h).2, hq, Option.map_some, hu, Core.VirtioTransport.enable, hv,
    ha, hl, hoff]
  rw [hoff] at hon
  by_cases h1 : value.toNat % 2 = 1
  · by_cases h2 : s.phase = .agreed <;>
      cases q.valid (mapOf table) (f.device.limits[s.queueSelect]?.getD 0) <;>
      simp only [h1, h2, hon] <;>
      first
        | exact ⟨rfl, hf⟩
        | exact ⟨rfl, hf.size, hf.descriptors, hf.available, hf.used⟩
  · by_cases h2 : s.phase = .live <;> simp only [h1, h2]
    · exact ⟨rfl, hf⟩
    · exact ⟨rfl, hf.size, hf.descriptors, hf.available, hf.used⟩

/-- Whether the device is asked to let go of the selected queue. -/
private theorem stops_eq {s : State} {f : Fixed} (h : Fits f s) (value : UInt64) :
    (if Core.VirtioTransport.stops (wordsOf s).status value ((wordsOf s).selected f).1 = 1 then
      Effect.stop (position (wordsOf s).turn) else .none) =
      readyEffect s (value.toNat % 2 == 1) := by
  have hv : (value &&& 1 == 0) = !(value.toNat % 2 == 1) := by
    have : (value &&& 1).toNat = value.toNat % 2 := by
      rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod value.toNat 1
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, this]
    simp
  have hl : ((wordsOf s).status &&& 15 == 15) = decide (s.phase = .live) := by
    rw [status_low h, show (15 : UInt64) = .ofNat Phase.live.bits from rfl, bits_eq]
  simp only [Core.VirtioTransport.stops, hv, hl, Words.selected, (slot_at h).1, (slot_at h).2,
    readyEffect]
  cases hq : s.queues[s.queueSelect]? with
  | none => simp
  | some q =>
    have hr : decide (0x100000000 ≤ (slotOf q).shape) = q.ready := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ready_iff (h.queues q (List.mem_of_getElem? hq))
    simp only [Option.map_some, Option.getD_some, hr]
    cases value.toNat % 2 == 1 <;> cases q.ready <;> by_cases hp : s.phase = .live <;> simp [hp]

private theorem place_word (offset : UInt64) (width : Width) (h : width ≠ .word) :
    Core.VirtioTransport.place offset (.ofNat width.bytes) = 11 := by
  cases width with
  | word => exact absurd rfl h
  | byte | half | double => rfl

private theorem half_lt (a : Nat) : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt a (by decide)

private theorem interrupt_lt {i : Nat} (h : i < 4) (v : Nat) : i ^^^ (i &&& v) < 4 :=
  Nat.xor_lt_two_pow (n := 2) h (Nat.lt_of_le_of_lt Nat.and_le_left h)

private theorem pair_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + 2 ^ 32 * b < 2 ^ 64 := by omega

/-- The features that a write leaves taken. -/
private theorem taken_eq {s : State} {f : Fixed} (h : Fits f s) (value : UInt64) :
    (wordsOf s).put 0x20 value (wordsOf s).taken 0 =
      if s.phase = .driver ∧ s.takenSelect < 2 then
        .ofNat (setHalf s.taken (s.takenSelect == 1) value.toNat)
      else (wordsOf s).taken := by
  have hs : ((wordsOf s).status &&& 15 != 3) = !decide (s.phase = .driver) := by
    rw [status_low h, bne, show (3 : UInt64) = .ofNat Phase.driver.bits from rfl, bits_eq]
  have hh : (wordsOf s).halves / 0x100000000 = .ofNat s.takenSelect :=
    pair_high h.offeredSelect h.takenSelect
  have hk : ∀ k < 2 ^ 32,
      (UInt64.ofNat s.takenSelect == .ofNat k) = decide (s.takenSelect = k) := by
    intro k hk
    have := h.takenSelect
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ofNat_eq_iff (by omega) (by omega)
  have h0 := hk 0 (by decide)
  have h1 := hk 1 (by decide)
  have : (wordsOf s).put 0x20 value (wordsOf s).taken 0 =
    if (wordsOf s).status &&& 15 != 3 then (wordsOf s).taken
    else if (wordsOf s).halves / 0x100000000 == .ofNat 0 then
      Core.VirtioTransport.low (wordsOf s).taken value
    else if (wordsOf s).halves / 0x100000000 == .ofNat 1 then
      Core.VirtioTransport.high (wordsOf s).taken value
    else (wordsOf s).taken := rfl
  rw [this, hs, hh, h0, h1]
  by_cases hp : s.phase = .driver
  · by_cases z : s.takenSelect = 0
    · simp [hp, z, wordsOf, low_eq _ h.taken]
    · by_cases w : s.takenSelect = 1
      · simp [hp, w, wordsOf, high_eq _ h.taken]
      · simp [hp, z, w, show ¬s.takenSelect < 2 by omega]
  · simp [hp]

/-- Whether the device hears of a queue. -/
private theorem hears_eq {s : State} {f : Fixed} (h : Fits f s) {q : Queue} (hq : Queue.Fits q) :
    Core.VirtioTransport.hears (wordsOf s).status (slotOf q).shape = 1 ↔
      s.phase = .live ∧ s.needsReset = false ∧ q.ready = true := by
  have hs : ∀ i < 4, (statusWord s.phase s.needsReset s.failed s.releasing i &&& 0x4f == 15) =
      (decide (s.phase = .live) && !s.needsReset) := by
    cases s.phase <;> cases s.needsReset <;> cases s.failed <;> cases s.releasing <;> decide
  have hr : decide (0x100000000 ≤ (slotOf q).shape) = q.ready := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ready_iff hq
  rw [Core.VirtioTransport.hears, hr,
    show ((wordsOf s).status &&& 0x4f == 15) = _ from hs s.interrupt h.interrupt]
  cases s.needsReset <;> cases q.ready <;> by_cases hp : s.phase = .live <;> simp [hp]

/-- A write to the status register that is no reset changes no more than the status. -/
private theorem writeStatus_shape (d : Device) (s : State) (value : Nat) (hz : value % 256 ≠ 0) :
      ∃ p b, (writeStatus d s value).1 = { s with phase := p, failed := b } ∧
        ((writeStatus d s value).2 = .none ∨ (writeStatus d s value).2 = .start) := by
  unfold writeStatus
  split
  · contradiction
  · split
    · exact ⟨_, _, rfl, .inl rfl⟩
    · split
      · exact ⟨_, _, rfl, .inl rfl⟩
      · split
        · split
          · unfold advance
            split
            · split <;> exact ⟨_, _, rfl, .inl rfl⟩
            · exact ⟨_, _, rfl, .inr rfl⟩
            · exact ⟨_, _, rfl, .inl rfl⟩
          · exact ⟨_, _, rfl, .inl rfl⟩
        · exact ⟨_, _, rfl, .inl rfl⟩

private theorem answer_parts (p : Phase) (n f r : Bool) : ∀ i < 4,
    statusWord p n f r i / 0x10000 = 0 ∧ statusWord p n f r i % 0x10000 = statusWord p n f r i ∧
      (statusWord p n f r i + 0x20000) / 0x10000 = 2 ∧
      (statusWord p n f r i + 0x20000) % 0x10000 = statusWord p n f r i := by
  apply each_interrupt <;> cases p <;> cases n <;> cases f <;> cases r <;> decide

/-- What the reset, the start and any other write to the status register come to. -/
private theorem status_eq {s : State} {f : Fixed} (h : Fits f s) (value : UInt64) :
    let next := Core.VirtioTransport.status (wordsOf s).status value f.offered f.required
      (wordsOf s).taken
    let r := writeStatus f.device s value.toNat
    let told := next / 0x10000
    (if told = 0 then ({ wordsOf s with status := next % 0x10000 }, .none)
    else if told = 2 then ({ wordsOf s with status := next % 0x10000 }, .start)
    else (⟨next % 0x10000, 0, Core.VirtioTransport.reset (wordsOf s).turn, 0,
      (wordsOf s).queues.map fun _ => ⟨0, 0, 0, 0⟩⟩,
      if told = 1 then .reset else if told = 3 then .release else .wait)) =
      (wordsOf r.1, r.2) ∧ Fits f r.1 := by
  by_cases hz : value.toNat % 256 = 0
  · have hn := resetAnswer_eq f s (.ofNat s.taken) value h.interrupt hz
    change Core.VirtioTransport.status (wordsOf s).status value f.offered f.required
      (wordsOf s).taken = _ at hn
    have hr : writeStatus f.device s value.toNat =
        (State.reset f.device s.generation (s.releasing || s.phase == .live), s.resetEffect) := by
      unfold writeStatus; rw [ite_eq_left hz]
    simp only [hn, hr]
    have ht : Core.VirtioTransport.reset (wordsOf s).turn = .ofNat (0 + 2 ^ 32 * s.generation) := by
      apply ofNat_toNat
      have := h.queueSelect
      have := h.generation
      rw [Core.VirtioTransport.reset, UInt64.toNat_mul, wordsOf, pair_high ‹_› ‹_›,
        toNat_ofNat (by omega)]
      simp only [UInt64.reduceToNat]; omega
    have hq : (wordsOf s).queues.map (fun _ => (⟨0, 0, 0, 0⟩ : Slot)) =
        (f.device.limits.map fun _ => Queue.reset).map slotOf := by
      simp only [wordsOf, List.map_map]
      apply List.ext_getElem
      · simp [Fixed.device, h.count]
      · intro i _ _; simp only [List.getElem_map]; rfl
    simp only [ht, hq]
    refine ⟨?_, Nat.zero_lt_succ _, half_lt 0, half_lt 0, half_lt 0, h.generation,
      Nat.mod_lt 0 (by decide), ?_, fun q hm => ?_⟩
    · unfold resetAnswer State.resetEffect
      cases hw : s.releasing <;> by_cases hp : s.phase = .live <;>
        simp (decide := true) [hp, wordsOf, State.reset, stored, Phase.bits]
    · simp [State.reset, Fixed.device]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨by decide, by decide, by decide, by decide⟩
  · have hn := writeStatus_eq _ f rfl s (.ofNat s.taken) value (toNat_ofNat h.taken).symm
      h.interrupt hz
    change Core.VirtioTransport.status (wordsOf s).status value f.offered f.required
      (wordsOf s).taken = _ at hn
    simp only [hn]
    obtain ⟨p, b, h1, h2⟩ := writeStatus_shape f.device s value.toNat hz
    obtain ⟨a1, a2, a3, a4⟩ := answer_parts p s.needsReset b s.releasing s.interrupt h.interrupt
    rw [h1]
    refine ⟨?_, { h with }⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> simp only [statusAnswer]
    · simp only [a1, a2]; rfl
    · simp only [a3, a4]; rfl

/-- A write to any register does what the specification's does. -/
theorem write_eq {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {s : State} {f : Fixed} (h : Fits f s) (offset : UInt64)
    (width : Width) (value : UInt64) :
    let r := Spec.VirtioTransport.write (mapOf table) f.device s offset.toNat width value.toNat
    (wordsOf s).write table f offset width value = (wordsOf r.1, r.2) ∧ Fits f r.1 := by
  by_cases hw : width = .word
  case neg =>
    simp only [Words.write, place_word offset width hw, Spec.VirtioTransport.write, ite_eq_left hw]
    exact ⟨rfl, h⟩
  subst hw
  generalize hn : offset.toNat = n
  simp only [Spec.VirtioTransport.write, ne_eq, not_true_eq_false, ite_false]
  have at_ : ∀ k : Nat, k < 2 ^ 64 → n = k → offset = .ofNat k :=
    fun k _ hk => ofNat_toNat (hn.trans hk)
  have h32 := half_lt value.toNat
  split
  · obtain rfl := at_ _ (by decide) rfl
    have e : Core.VirtioTransport.low (wordsOf s).halves value =
        .ofNat (value.toNat % 2 ^ 32 + 2 ^ 32 * s.takenSelect) := by
      rw [wordsOf, low_eq _ (pair_lt h.offeredSelect h.takenSelect), setLow_pair h.offeredSelect]
    refine ⟨?_, { h with offeredSelect := h32 }⟩
    change ({ wordsOf s with halves := Core.VirtioTransport.low (wordsOf s).halves value },
      Effect.none) = _
    rw [e]; rfl
  · obtain rfl := at_ _ (by decide) rfl
    change ({ wordsOf s with taken := (wordsOf s).put 0x20 value (wordsOf s).taken 0 },
      Effect.none) = _ ∧ _
    rw [taken_eq h]
    split
    · exact ⟨rfl, { h with taken := setHalf_lt _ h.taken _ _ }⟩
    · exact ⟨rfl, h⟩
  · obtain rfl := at_ _ (by decide) rfl
    have e : Core.VirtioTransport.high (wordsOf s).halves value =
        .ofNat (s.offeredSelect + 2 ^ 32 * (value.toNat % 2 ^ 32)) := by
      rw [wordsOf, high_eq _ (pair_lt h.offeredSelect h.takenSelect), setHigh_pair h.offeredSelect]
    refine ⟨?_, { h with takenSelect := h32 }⟩
    change ({ wordsOf s with halves := Core.VirtioTransport.high (wordsOf s).halves value },
      Effect.none) = _
    rw [e]; rfl
  · obtain rfl := at_ _ (by decide) rfl
    have e : Core.VirtioTransport.low (wordsOf s).turn value =
        .ofNat (value.toNat % 2 ^ 32 + 2 ^ 32 * s.generation) := by
      rw [wordsOf, low_eq _ (pair_lt h.queueSelect h.generation), setLow_pair h.queueSelect]
    refine ⟨?_, { h with queueSelect := h32 }⟩
    change ({ wordsOf s with turn := Core.VirtioTransport.low (wordsOf s).turn value },
      Effect.none) = _
    rw [e]; rfl
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with shape := (wordsOf s).put 0x38 value q.shape q.shape })
      (fun q => { q with size := value.toNat % 2 ^ 32 })
      (fun q hq => by
        have hr : q.ready.toNat < 2 ^ 32 := by cases q.ready <;> decide
        simp only [put_eq h hq 0x38 value _ false (by simp)]
        split
        · simp only [slotOf, Bool.false_eq_true, ite_false, low_eq _ (pair_lt hq.size hr),
            setLow_pair hq.size]
        · rfl)
      (fun q hq => { hq with size := h32 })
    exact ⟨Prod.ext hw rfl, hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := enable_eq o hcap h value
    exact ⟨Prod.ext hw (stops_eq h value), hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    have hp : position value = value.toNat % 2 ^ 32 := by
      rw [position, UInt64.toNat_mod]; rfl
    have hl : (wordsOf s).queues[position value]? = s.queues[value.toNat % 2 ^ 32]?.map slotOf := by
      rw [hp]; exact List.getElem?_map ..
    change (match (wordsOf s).queues[position value]? with
      | some q => (wordsOf s, if Core.VirtioTransport.hears (wordsOf s).status q.shape = 1 then
          Effect.notify (position value) else .none)
      | none => (wordsOf s, .none)) = _ ∧ _
    rw [hl, hp]
    cases hq : s.queues[value.toNat % 2 ^ 32]? with
    | none => exact ⟨rfl, h⟩
    | some q =>
      simp only [Option.map_some, hears_eq h (h.queues q (List.mem_of_getElem? hq))]
      split
      · exact ⟨rfl, h⟩
      · exact ⟨rfl, h⟩
  · obtain rfl := at_ _ (by decide) rfl
    refine ⟨?_, { h with interrupt := interrupt_lt h.interrupt _ }⟩
    have e := acknowledge_eq s.phase s.needsReset s.failed s.releasing value s.interrupt h.interrupt
    exact Prod.ext (congrArg (fun w => { wordsOf s with status := w }) e) rfl
  · obtain rfl := at_ _ (by decide) rfl
    exact status_eq h value
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with descriptors := (wordsOf s).put 0x80 value q.descriptors q.shape })
      (fun q => { q with descriptors := setHalf q.descriptors false value.toNat })
      (fun q hq => by
        simp only [put_eq h hq 0x80 value _ false (by simp)]
        split
        · simp only [slotOf, Bool.false_eq_true, ite_false, low_eq _ hq.descriptors]
        · rfl)
      (fun q hq => { hq with descriptors := setHalf_lt _ hq.descriptors false _ })
    exact ⟨Prod.ext hw rfl, hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with descriptors := (wordsOf s).put 0x84 value q.descriptors q.shape })
      (fun q => { q with descriptors := setHalf q.descriptors true value.toNat })
      (fun q hq => by
        simp only [put_eq h hq 0x84 value _ true (by simp)]
        split
        · simp only [slotOf, ite_true, high_eq _ hq.descriptors]
        · rfl)
      (fun q hq => { hq with descriptors := setHalf_lt _ hq.descriptors true _ })
    exact ⟨Prod.ext hw rfl, hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with available := (wordsOf s).put 0x90 value q.available q.shape })
      (fun q => { q with available := setHalf q.available false value.toNat })
      (fun q hq => by
        simp only [put_eq h hq 0x90 value _ false (by simp)]
        split
        · simp only [slotOf, Bool.false_eq_true, ite_false, low_eq _ hq.available]
        · rfl)
      (fun q hq => { hq with available := setHalf_lt _ hq.available false _ })
    exact ⟨Prod.ext hw rfl, hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with available := (wordsOf s).put 0x94 value q.available q.shape })
      (fun q => { q with available := setHalf q.available true value.toNat })
      (fun q hq => by
        simp only [put_eq h hq 0x94 value _ true (by simp)]
        split
        · simp only [slotOf, ite_true, high_eq _ hq.available]
        · rfl)
      (fun q hq => { hq with available := setHalf_lt _ hq.available true _ })
    exact ⟨Prod.ext hw rfl, hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with used := (wordsOf s).put 0xa0 value q.used q.shape })
      (fun q => { q with used := setHalf q.used false value.toNat })
      (fun q hq => by
        simp only [put_eq h hq 0xa0 value _ false (by simp)]
        split
        · simp only [slotOf, Bool.false_eq_true, ite_false, low_eq _ hq.used]
        · rfl)
      (fun q hq => { hq with used := setHalf_lt _ hq.used false _ })
    exact ⟨Prod.ext hw rfl, hf⟩
  · obtain rfl := at_ _ (by decide) rfl
    obtain ⟨hw, hf⟩ := queue_eq h
      (fun q => { q with used := (wordsOf s).put 0xa4 value q.used q.shape })
      (fun q => { q with used := setHalf q.used true value.toNat })
      (fun q hq => by
        simp only [put_eq h hq 0xa4 value _ true (by simp)]
        split
        · simp only [slotOf, ite_true, high_eq _ hq.used]
        · rfl)
      (fun q hq => { hq with used := setHalf_lt _ hq.used true _ })
    exact ⟨Prod.ext hw rfl, hf⟩
  · next h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    have : Core.VirtioTransport.place offset (.ofNat Width.word.bytes) = 11 := by
      have e : ∀ k : UInt64, ¬n = k.toNat → (offset == k) = false := by
        intro k hk
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact hk hn.symm
      simp [Core.VirtioTransport.place, Width.bytes, e 0x14 h1, e 0x20 h2, e 0x24 h3,
        e 0x30 h4, e 0x38 h5, e 0x44 h6, e 0x50 h7, e 0x64 h8, e 0x70 h9,
        e 0x80 h10, e 0x84 h11, e 0x90 h12, e 0x94 h13, e 0xa0 h14, e 0xa4 h15]
    simp only [Words.write, this]
    exact ⟨rfl, h⟩

/-! ## Reads -/

/-- What the core reads at each offset that has a register. -/
private theorem read_at (status halves turn identity offered limit shape : UInt64) :
    let at_ (offset : UInt64) :=
      Core.VirtioTransport.read offset 4 status halves turn identity offered limit shape
    at_ 0x00 = 0x74726976 ∧
    at_ 0x04 = 2 ∧
    at_ 0x08 = identity % 0x100000000 ∧
    at_ 0x0c = identity / 0x100000000 ∧
    at_ 0x10 = (if halves % 0x100000000 == 0 then offered % 0x100000000
        else if halves % 0x100000000 == 1 then offered / 0x100000000 else 0) ∧
    at_ 0x34 = limit ∧
    at_ 0x44 = shape / 0x100000000 ∧
    at_ 0x60 = status / 0x100 ∧
    at_ 0x70 = (if status &&& 0x20 == 0 then status % 0x100
        else (status ||| 0x40) &&& 0xdf) ∧
    at_ 0xb0 = 0xffffffff ∧
    at_ 0xb4 = 0xffffffff ∧
    at_ 0xb8 = 0xffffffff ∧
    at_ 0xbc = 0xffffffff ∧
    at_ 0xfc = turn / 0x100000000 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stored_lt (s : State) : stored s < 256 := by
  unfold stored
  have : s.phase.bits ≤ 15 := by cases s.phase <;> decide
  split <;> split <;> split <;> omega

private theorem status_at (p : Phase) (n f r : Bool) : ∀ i < 4,
    (if statusWord p n f r i &&& 0x20 == 0 then statusWord p n f r i % 0x100
      else (statusWord p n f r i ||| 0x40) &&& 0xdf) =
      .ofNat (p.bits + (if n || r then 64 else 0) + (if f then 128 else 0)) := by
  apply each_interrupt <;> cases p <;> cases n <;> cases f <;> cases r <;> decide

/-- A read of any register answers as the specification's. -/
theorem read_eq {s : State} {f : Fixed} (h : Fits f s) (offset : UInt64) (width : Width) :
    ((wordsOf s).read f offset width).toNat =
      Spec.VirtioTransport.read f.device s offset.toNat width := by
  by_cases hw : width = .word
  case neg =>
    simp only [Words.read, Core.VirtioTransport.read, Spec.VirtioTransport.read, ite_eq_left hw]
    cases width <;> first | rfl | exact absurd rfl hw
  subst hw
  generalize hn : offset.toNat = n
  simp only [Spec.VirtioTransport.read, ne_eq, not_true_eq_false, ite_false]
  have at_ : ∀ k : Nat, k < 2 ^ 64 → n = k → offset = .ofNat k :=
    fun k _ hk => ofNat_toNat (hn.trans hk)
  have hr : (wordsOf s).read f offset .word = Core.VirtioTransport.read offset 4 (wordsOf s).status
      (wordsOf s).halves (wordsOf s).turn f.identity f.offered ((wordsOf s).selected f).2
      ((wordsOf s).selected f).1 := rfl
  have hst : (wordsOf s).status.toNat = stored s + 256 * s.interrupt := toNat_ofNat (by
    have := stored_lt s
    have := h.interrupt
    omega)
  have hlt := stored_lt s
  rw [hr]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ :=
    read_at (wordsOf s).status (wordsOf s).halves (wordsOf s).turn f.identity f.offered
      ((wordsOf s).selected f).2 ((wordsOf s).selected f).1
  split
  · obtain rfl := at_ _ (by decide) rfl
    exact congrArg UInt64.toNat r1
  · obtain rfl := at_ _ (by decide) rfl
    exact congrArg UInt64.toNat r2
  · obtain rfl := at_ _ (by decide) rfl
    exact (congrArg UInt64.toNat r3).trans (UInt64.toNat_mod ..)
  · obtain rfl := at_ _ (by decide) rfl
    exact (congrArg UInt64.toNat r4).trans (UInt64.toNat_div ..)
  · obtain rfl := at_ _ (by decide) rfl
    refine (congrArg UInt64.toNat r5).trans ?_
    have hh : (wordsOf s).halves % 0x100000000 = .ofNat s.offeredSelect :=
      pair_low h.offeredSelect h.takenSelect
    have hk : ∀ k < 2 ^ 32, (UInt64.ofNat s.offeredSelect == .ofNat k) =
        decide (s.offeredSelect = k) := by
      intro k hk
      have := h.offeredSelect
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact ofNat_eq_iff (by omega) (by omega)
    have h0 := hk 0 (by decide)
    have h1 := hk 1 (by decide)
    have := f.offered.toNat_lt
    simp only [hh, show (0 : UInt64) = .ofNat 0 from rfl, show (1 : UInt64) = .ofNat 1 from rfl,
      h0, h1, Fixed.device]
    by_cases z : s.offeredSelect = 0
    · simp [z]
    · by_cases w : s.offeredSelect = 1
      · simp [w]; omega
      · simp [z, w, show ¬s.offeredSelect < 2 by omega]
  · obtain rfl := at_ _ (by decide) rfl
    refine (congrArg UInt64.toNat r6).trans ?_
    rw [limit_at h, toNat_ofNat (Nat.lt_trans (limit_lt f _) (by decide))]
  · obtain rfl := at_ _ (by decide) rfl
    refine (congrArg UInt64.toNat r7).trans ?_
    rw [Words.selected, (slot_at h).1, (slot_at h).2]
    cases hq : s.queues[s.queueSelect]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      decide
    | some q =>
      have hr : q.ready.toNat < 2 ^ 32 := by cases q.ready <;> decide
      simp only [Option.map_some, Option.getD_some]
      rw [slotOf, pair_high (h.queues q (List.mem_of_getElem? hq)).size hr, toNat_ofNat (by omega)]
  · obtain rfl := at_ _ (by decide) rfl
    refine (congrArg UInt64.toNat r8).trans ?_
    rw [UInt64.toNat_div, hst]
    simp only [UInt64.reduceToNat]; omega
  · obtain rfl := at_ _ (by decide) rfl
    refine (congrArg UInt64.toNat (r9.trans
      (status_at s.phase s.needsReset s.failed s.releasing s.interrupt h.interrupt))).trans ?_
    refine toNat_ofNat ?_
    cases s.phase <;> cases s.needsReset <;> cases s.failed <;> cases s.releasing <;> decide
  · obtain rfl := at_ _ (by decide) rfl
    exact congrArg UInt64.toNat r10
  · obtain rfl := at_ _ (by decide) rfl
    exact congrArg UInt64.toNat r11
  · obtain rfl := at_ _ (by decide) rfl
    exact congrArg UInt64.toNat r12
  · obtain rfl := at_ _ (by decide) rfl
    exact congrArg UInt64.toNat r13
  · obtain rfl := at_ _ (by decide) rfl
    refine (congrArg UInt64.toNat r14).trans ?_
    have := h.generation
    rw [wordsOf, pair_high h.queueSelect h.generation, toNat_ofNat (by omega)]
    omega
  · next h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    have e : ∀ k : UInt64, ¬n = k.toNat → (offset == k) = false := by
      intro k hk
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact hk hn.symm
    simp [Core.VirtioTransport.read, e 0x00 h1, e 0x04 h2, e 0x08 h3, e 0x0c h4, e 0x10 h5,
      e 0x34 h6, e 0x44 h7, e 0x60 h8, e 0x70 h9, e 0xb0 h10, e 0xb4 h11, e 0xb8 h12, e 0xbc h13,
      e 0xfc h14]

/-! ## Runs -/

/-- One event leaves what the specification's does, and has its effect. -/
theorem step_eq {table : List Line} (o : Ordered (mapOf table)) (hcap : table.length < 65536)
    {s : State} {f : Fixed} (h : Fits f s) (e : Event) :
    (wordsOf s).step table f e = (wordsOf (specStep table f s e).1, (specStep table f s e).2) ∧
      Fits f (specStep table f s e).1 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := signal_eq s.phase s.needsReset s.failed s.releasing s.interrupt h.interrupt
  have hor : ∀ v < 4, s.interrupt ||| v < 4 := fun v hv => Nat.or_lt_two_pow (n := 2) h.interrupt hv
  cases e with
  | write offset width value => exact write_eq o hcap h offset width value
  | usedBuffer =>
    exact ⟨Prod.ext (congrArg (fun w => { wordsOf s with status := w }) h0) rfl,
      { h with interrupt := hor 1 (by decide) }⟩
  | configurationChanged =>
    have hr : Core.VirtioTransport.renew (wordsOf s).turn =
        .ofNat (s.queueSelect + 2 ^ 32 * ((s.generation + 1) % 2 ^ 32)) := by
      apply ofNat_toNat
      have := h.queueSelect
      have := h.generation
      rw [Core.VirtioTransport.renew, wordsOf, UInt64.toNat_add, toNat_ofNat (by omega)]
      simp only [UInt64.reduceToNat]; omega
    have hw : (wordsOf s).step table f .configurationChanged =
        ({ wordsOf s with
          status := Core.VirtioTransport.signal (wordsOf s).status 1
          turn := Core.VirtioTransport.renew (wordsOf s).turn }, .none) := rfl
    rw [hr, show Core.VirtioTransport.signal (wordsOf s).status 1 = _ from h1] at hw
    exact ⟨hw, { h with interrupt := hor 2 (by decide), generation := half_lt _ }⟩
  | broken =>
    refine ⟨Prod.ext (congrArg (fun w => { wordsOf s with status := w }) h2) rfl, { h with
      interrupt := ?_ }⟩
    simp only [specStep, State.broken]
    split
    · exact hor 2 (by decide)
    · exact h.interrupt
  | released =>
    exact ⟨Prod.ext (congrArg (fun w => { wordsOf s with status := w }) h3) rfl, { h with }⟩
  | stopped queue =>
    have hl : ((wordsOf s).status &&& 15 == 15) = decide (s.phase = .live) := by
      rw [status_low h, show (15 : UInt64) = .ofNat Phase.live.bits from rfl, bits_eq]
    have hq : (wordsOf s).queues[queue]? = s.queues[queue]?.map slotOf := List.getElem?_map ..
    simp only [Words.step, specStep, State.stopped, hq]
    cases hq : s.queues[queue]? with
    | none => exact ⟨rfl, h⟩
    | some q =>
      have hf := h.queues q (List.mem_of_getElem? hq)
      have hr : q.ready.toNat < 2 ^ 32 := by cases q.ready <;> decide
      simp only [Option.map_some, Core.VirtioTransport.stopped, hl, decide_eq_true_eq]
      by_cases hp : s.phase = .live
      · rw [ite_eq_left hp, ite_eq_left hp]
        refine ⟨Prod.ext ?_ rfl, { h with count := ?_, queues := fun q' hm => ?_ }⟩
        · have : (slotOf q).shape % 0x100000000 = .ofNat q.size := pair_low hf.size hr
          simp only [this, wordsOf, List.map_set]
          rfl
        · rw [List.length_set]; exact h.count
        · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
          · exact h.queues q' hm
          · exact ⟨hf.size, hf.descriptors, hf.available, hf.used⟩
      · rw [ite_eq_right hp, ite_eq_right hp]
        refine ⟨Prod.ext ?_ rfl, h⟩
        have : (wordsOf s).queues[queue]? = some (slotOf q) := by
          simp only [wordsOf, List.getElem?_map, hq, Option.map_some]
        exact congrArg (fun qs => { wordsOf s with queues := qs }) (set_same this)

/-- The words after a run of events, and every effect. -/
def Words.run (table : List Line) (f : Fixed) : Words → List Event → Words × List Effect
  | w, [] => (w, [])
  | w, e :: events =>
    let (w, effect) := w.step table f e
    let (w, effects) := w.run table f events
    (w, effect :: effects)

/-- The specification's state after a run of events, and every effect. -/
def specRun (table : List Line) (f : Fixed) : State → List Event → State × List Effect
  | s, [] => (s, [])
  | s, e :: events =>
    let (s, effect) := specStep table f s e
    let (s, effects) := specRun table f s events
    (s, effect :: effects)

/-- What the face keeps, after any run, stands for the specification's state. -/
theorem run_eq {table : List Line} (o : Ordered (mapOf table)) (hcap : table.length < 65536)
    {f : Fixed} (events : List Event) : ∀ {s : State}, Fits f s →
      (wordsOf s).run table f events =
          (wordsOf (specRun table f s events).1, (specRun table f s events).2) ∧
        Fits f (specRun table f s events).1 := by
  induction events with
  | nil => intro s h; exact ⟨rfl, h⟩
  | cons e events ih =>
    intro s h
    obtain ⟨he, hf⟩ := step_eq o hcap h e
    obtain ⟨hr, hf⟩ := ih hf
    simp only [Words.run, specRun, he, hr]
    exact ⟨trivial, hf⟩

/-- A device starts reset. -/
theorem new_eq (f : Fixed) :
    Words.new f = wordsOf (State.reset f.device 0) ∧ Fits f (State.reset f.device 0) := by
  refine ⟨?_, Nat.zero_lt_succ _, half_lt 0, half_lt 0, half_lt 0, half_lt 0,
    Nat.mod_lt 0 (by decide), by simp [State.reset, Fixed.device], fun q hm => ?_⟩
  · simp only [Words.new, wordsOf, State.reset, Fixed.device, List.map_map]
    rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- **The face's transport is the specification's.**  From a new device, over any table of
the guest's memory that the monitor can build and any run of the driver's writes and the
device's events: every effect, every register at every offset and width, the interrupt
line, and the words that say where each queue is are the specification's. -/
theorem transport_eq_spec {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (f : Fixed) (events : List Event) :
    let w := (Words.new f).run table f events
    let s := specRun table f (State.reset f.device 0) events
    w.2 = s.2 ∧ (∀ offset width, (w.1.read f offset width).toNat =
        Spec.VirtioTransport.read f.device s.1 offset.toNat width) ∧
      w.1.line = s.1.line ∧ w.1 = wordsOf s.1 := by
  obtain ⟨hn, h⟩ := new_eq f
  obtain ⟨hr, h⟩ := run_eq o hcap events h
  simp only [hn, hr]
  exact ⟨trivial, read_eq h, (signal_eq _ _ _ _ _ h.interrupt).2.2.2.2, trivial⟩

/-- Every state that a run reaches is well formed. -/
theorem run_wellFormed (table : List Line) (f : Fixed) (events : List Event) : ∀ {s : State},
    WellFormed (mapOf table) f.device s →
      WellFormed (mapOf table) f.device (specRun table f s events).1 := by
  induction events with
  | nil => exact id
  | cons e events ih =>
    intro s wf
    refine ih ?_
    cases e with
    | write offset width value => exact write_wellFormed wf offset.toNat width value.toNat
    | usedBuffer | configurationChanged | broken =>
      exact ⟨wf.features, wf.early, wf.queues, wf.waits⟩
    | released => exact released_wellFormed wf
    | stopped queue => exact stopped_wellFormed wf queue

/-- **A device is only told of queues it can use.**  After any run, the words of a queue
that the linked core calls enabled are those of a queue that the specification calls
valid: its size is within its limit, and its three areas lie in the guest's RAM. -/
theorem enabled_is_valid {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (f : Fixed) (events : List Event) {i : Nat} {w : Slot}
    (hw : ((Words.new f).run table f events).1.queues[i]? = some w)
    (hr : 0x100000000 ≤ w.shape) :
    ∃ q limit, w = slotOf q ∧ f.limits[i]? = some limit ∧
      q.valid (mapOf table) limit.toNat = true := by
  obtain ⟨hn, h⟩ := new_eq f
  have wf := run_wellFormed table f events (reset_wellFormed (mapOf table) f.device 0)
  obtain ⟨he, h⟩ := run_eq o hcap events h
  rw [hn, he, wordsOf, List.getElem?_map] at hw
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hf := h.queues q (List.mem_of_getElem? hq)
  obtain ⟨limit, hl, hv⟩ := wf.queues i q hq ((ready_iff hf).mp hr)
  rw [Fixed.device, List.getElem?_map] at hl
  obtain ⟨limit, hi, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨q, limit, rfl, hi, hv⟩

/-! ## A confined device -/

/-- The face's words for a device confined to a pool: it sets the feature's bit in what
is offered and in what is required. -/
def Fixed.confined (f : Fixed) : Fixed :=
  { f with offered := f.offered ||| 0x200000000, required := f.required ||| 0x200000000 }

/-- They describe the specification's confined device. -/
theorem confined_device (f : Fixed) : f.confined.device = f.device.confined := by
  simp only [Fixed.confined, Fixed.device, Device.confined, accessPlatform, UInt64.toNat_or]
  rfl

/-- The table that the face checks a confined device's queues against: its pool. -/
def poolTable (base size : UInt64) : List Line := [⟨base, size, 0⟩]

/-- **A confined device keeps to its pool.**  After any run, each area of a queue that the
linked core calls enabled is aligned and lies in the pool, whatever else the guest's
memory holds. -/
theorem confined_in_pool {pool : Spec.GuestMem.Region} (hp : pool.endAddr < 2 ^ 64)
    (hs : pool.size.toNat % pageSize = 0) (f : Fixed) (events : List Event)
    {i : Nat} {w : Slot}
    (hw : ((Words.new f.confined).run (poolTable pool.base.val pool.size) f.confined
      events).1.queues[i]? = some w)
    (hr : 0x100000000 ≤ w.shape) :
    ∃ q, w = slotOf q ∧ ∀ a ∈ q.areas, a.1 % a.2.1 = 0 ∧ pool.base.toNat ≤ a.1 ∧
      a.1 + a.2.2 ≤ pool.endAddr := by
  have hm : mapOf (poolTable pool.base.val pool.size) = reach [] (some pool) := rfl
  have o : Ordered (mapOf (poolTable pool.base.val pool.size)) := by
    rw [hm]
    exact ⟨by simpa [reach] using ⟨hp, hs⟩, List.pairwise_singleton _ _⟩
  obtain ⟨q, limit, he, _, hv⟩ := enabled_is_valid o (by simp [poolTable]) f.confined events hw hr
  rw [hm] at hv
  exact ⟨q, he, valid_in_pool hp hv⟩

/-! ## Letting go -/

/-- What the device holds after an event, in the state that follows.  It says that it has
let go only once it has. -/
def heldStep (held : Held) (e : Event) (s : State) (effect : Effect) : Held :=
  match e with
  | .released => fun _ => false
  | .stopped queue => held.without queue
  | _ => held.told s effect

/-- What it holds after a run that starts in `s`. -/
def heldRun (table : List Line) (f : Fixed) : State → Held → List Event → Held
  | _, held, [] => held
  | s, held, e :: events =>
    let (s, effect) := specStep table f s e
    heldRun table f s (heldStep held e s effect) events

/-- After any run the registers own up to every queue that the device holds. -/
theorem run_shows (table : List Line) (f : Fixed) (events : List Event) : ∀ {s : State}
    {held : Held}, Shows s held →
      Shows (specRun table f s events).1 (heldRun table f s held events) := by
  induction events with
  | nil => exact id
  | cons e events ih =>
    intro s held h
    refine ih ?_
    cases e with
    | write offset width value => exact write_shows h offset.toNat width value.toNat
    | usedBuffer | configurationChanged | broken => exact h
    | released => exact released_shows s
    | stopped queue => exact stopped_shows h queue

/-- **A reset is finished when the device has let go.**  After any run from a new device, if
the linked core reads the status register as 0 then the device holds none of the queues it
was ever told of, and the guest may use their memory again. -/
theorem zero_after_run {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (f : Fixed) (events : List Event)
    (hz : ((Words.new f).run table f events).1.read f 0x70 .word = 0) (i : Nat) :
    heldRun table f (State.reset f.device 0) (fun _ => false) events i = false := by
  have h := (transport_eq_spec o hcap f events).2.1 0x70 .word
  rw [hz] at h
  have start : Shows (State.reset f.device 0) fun _ => false := by intro _ h; cases h
  exact zero_is_let_go (run_shows table f events start) h.symm i

end Odo.Refinement.VirtioTransport
