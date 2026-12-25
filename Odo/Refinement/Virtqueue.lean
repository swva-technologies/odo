-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Core.Virtqueue
import Odo.Refinement.DistributorBits
import Odo.Refinement.MemoryMap
import Odo.Spec.Virtqueue

/-!
# The split virtqueue: the core meets its specification

`walkFrom`, `take` and `give` are the calls the face makes, over whatever each read of
the guest's memory returned.  `walk_eq_spec` and `take_eq_spec` hold for every such
answer, and so for every way the guest can rewrite its memory during a walk.
`walk_bounded` states that a walk reads at most as many descriptors as the queue has.
-/

namespace Odo.Refinement.Virtqueue

open Odo.Spec.Virtqueue
open Odo.Spec.MemoryMap (Ordered resolveRam)
open Odo.Refinement.MemoryMap (Line mapOf ask buffer_eq_spec)
open Odo.Refinement.Distributor (shl_testBit shr_testBit)

/-! ## The calls the face makes -/

/-- What each descriptor read returned, as two words: the address and the detail. -/
abbrev Words := Nat → Nat → UInt64 × UInt64

/-- The descriptor that two words hold. -/
def descriptorOf (w : UInt64 × UInt64) : Descriptor where
  address := w.1
  length := w.2.toUInt32
  flags := (w.2 / 0x100000000).toUInt16
  next := (w.2 / 0x1000000000000).toUInt16

/-- The descriptors that were read. -/
def readsOf (words : Words) : Reads := fun k i => descriptorOf (words k i)

/-- What `check` refused a descriptor for. -/
def reason (answer : UInt64) : Refusal :=
  if answer = 0x8000000000000000 then .indirect
  else if answer = 0x8000000000000001 then .order
  else .tooLong

/-- The word that holds an entry's bit, if a table of them has it. -/
def bits (seen : List UInt64) (entry : UInt64) : UInt64 := seen[(entry / 64).toNat]?.getD 0

/-- The loop of a walk, and the number of descriptors it read. -/
def walkFrom (table : List Line) (size : UInt64) (words : Words) :
    (fuel : Nat) → (seen : List UInt64) → (walk : UInt64) → (sofar : List Buffer) →
      (entry : UInt64) → Except Refusal (List Buffer) × Nat
  | 0, _, _, sofar, _ => (.error .cycle, sofar.length)
  | fuel + 1, seen, walk, sofar, entry =>
    let admitted := Core.Virtqueue.admit entry size (bits seen entry)
    if admitted = 1 then (.error .entryOutOfRange, sofar.length)
    else if admitted = 2 then (.error .cycle, sofar.length)
    else
      let (address, detail) := words sofar.length entry.toNat
      let after := Core.Virtqueue.check detail walk
      let length := detail % 0x100000000
      if 0x8000000000000000 ≤ after then (.error (reason after), sofar.length + 1)
      else match ask table address fun l =>
          Core.MemoryMap.buffer address l.base l.size l.use length with
        | .error _ => (.error .outOfBounds, sofar.length + 1)
        | .ok place =>
          let sofar := ⟨entry.toNat, place, length.toNat, 0x200000000 ≤ after⟩ :: sofar
          let next := Core.Virtqueue.next detail
          if next = 0x10000 then (.ok sofar.reverse, sofar.length)
          else
            let seen := seen.set (entry / 64).toNat (Core.Virtqueue.mark entry (bits seen entry))
            walkFrom table size words fuel seen after sofar next

/-- A walk from `head`, with `count` words for the bits of the entries met. -/
def walk (table : List Line) (count : Nat) (size : UInt64) (words : Words) (head : UInt64) :
    Except Refusal (List Buffer) × Nat :=
  walkFrom table size words (size.toNat + 1) (List.replicate count 0) 0 [] head

/-- What the face keeps of a queue: its size, and its two positions. -/
structure Device where
  /-- The queue's size. -/
  size : UInt64
  /-- The index of the next chain to take. -/
  taken : UInt64
  /-- The index of the next chain to give back. -/
  returned : UInt64
  /-- How many it gave back since it last asked whether to interrupt. -/
  owed : UInt64

/-- Takes the next chain, if one waits. -/
def Device.take (table : List Line) (count : Nat) (d : Device) (published : UInt16)
    (heads : Nat → UInt16) (words : Words) : Except Refusal (Option Chain × Device) :=
  let waiting := Core.Virtqueue.waiting d.size published.toUInt64 d.taken
  if waiting = 0 then .ok (none, d)
  else if waiting = 0x10000 then .error .overrun
  else
    let head := (heads (Core.Virtqueue.slot d.size d.taken).toNat).toUInt64
    match (walk table count d.size words head).1 with
    | .error e => .error e
    | .ok buffers =>
      .ok (some ⟨head.toNat, buffers⟩, { d with taken := Core.Virtqueue.advance d.taken })

/-- Gives a chain back. -/
def Device.give (d : Device) (head : UInt16) (written : UInt32) :
    UInt64 × UInt64 × UInt64 × Device :=
  let index := Core.Virtqueue.advance d.returned
  (Core.Virtqueue.slot d.size d.returned, Core.Virtqueue.element head.toUInt64 written.toUInt64,
    index,
    { d with returned := index, owed := Core.Virtqueue.owe d.owed })

/-- Asks whether to interrupt the driver. -/
def Device.signal (d : Device) (named : Bool) (asked : UInt16) : Bool × Device :=
  (Core.Virtqueue.signal (if named then 1 else 0) asked.toUInt64 d.returned d.owed != 0,
    { d with owed := 0 })

/-! ## Words -/

private theorem detail_parts (w : UInt64 × UInt64) :
    (descriptorOf w).length.toNat = w.2.toNat % 2 ^ 32 ∧
      (descriptorOf w).flags.toNat = w.2.toNat / 2 ^ 32 % 2 ^ 16 ∧
      (descriptorOf w).next.toNat = w.2.toNat / 2 ^ 48 := by
  have := w.2.toNat_lt
  refine ⟨UInt64.toNat_toUInt32 _, ?_, ?_⟩
  · simp only [descriptorOf, UInt64.toNat_toUInt16, UInt64.toNat_div]; rfl
  · simp only [descriptorOf, UInt64.toNat_toUInt16, UInt64.toNat_div, UInt64.reduceToNat]; omega

private theorem and_ne_zero (n k : Nat) : n &&& 2 ^ k ≠ 0 ↔ n.testBit k = true := by
  constructor
  · intro h
    cases ht : n.testBit k
    · refine absurd (Nat.eq_of_testBit_eq fun b => ?_) h
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hb : k = b
      · rw [← hb, ht]; rfl
      · simp [hb]
    · rfl
  · intro h h0
    have := congrArg (Nat.testBit · k) h0
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, h, Nat.zero_testBit] at this
    exact absurd this (by decide)

private theorem bit64 (w m : UInt64) (k : Nat) (hm : m.toNat = 2 ^ k) :
    (w &&& m != 0) = w.toNat.testBit k := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, hm]
  exact and_ne_zero ..

private theorem flag_eq (w : UInt64 × UInt64) (m : UInt16) (k : Nat) (hk : k < 16)
    (hm : m.toNat = 2 ^ k) :
    ((descriptorOf w).flags &&& m != 0) = w.2.toNat.testBit (32 + k) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt16.toNat_inj, UInt16.toNat_and, hm,
    (detail_parts w).2.1]
  refine (and_ne_zero ..).trans ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm k]
  simp [hk]

private theorem flags_eq (w : UInt64 × UInt64) :
    (descriptorOf w).goesOn = w.2.toNat.testBit 32 ∧
      (descriptorOf w).writable = w.2.toNat.testBit 33 ∧
      (descriptorOf w).indirect = w.2.toNat.testBit 34 :=
  ⟨flag_eq w 1 0 (by decide) rfl, flag_eq w 2 1 (by decide) rfl, flag_eq w 4 2 (by decide) rfl⟩

/-! ## The loop's own state -/

/-- What the bits of a walk say of the buffers it accepted. -/
structure Marks (count : Nat) (seen : List UInt64) (sofar : List Buffer) : Prop where
  /-- There are `count` words of bits. -/
  length : seen.length = count
  /-- An entry's bit is set if it was met. -/
  met : ∀ i < 64 * count,
    (seen[i / 64]?.getD 0).toNat.testBit (i % 64) = sofar.any (·.entry == i)

/-- What all that a walk keeps says of them. -/
structure Keeps (count : Nat) (seen : List UInt64) (walk : UInt64) (sofar : List Buffer) :
    Prop where
  /-- The bits say which entries were met. -/
  marks : Marks count seen sofar
  /-- The word is the bytes, and whether the device may write. -/
  word : walk.toNat = total sofar + 2 ^ 33 * (sofar.any (·.writable)).toNat
  /-- The bytes are not too many. -/
  bytes : total sofar ≤ 2 ^ 32

/-- A walk starts with nothing. -/
private theorem marks_nil (count : Nat) : Marks count (List.replicate count 0) [] := by
  refine ⟨List.length_replicate, fun i hi => ?_⟩
  rw [List.getElem?_replicate, ite_eq_left (by omega)]
  exact Nat.zero_testBit _

private theorem bits_eq (seen : List UInt64) (entry : UInt64) :
    bits seen entry = seen[entry.toNat / 64]?.getD 0 := by
  rw [bits, UInt64.toNat_div]; rfl

private theorem low6 (entry : UInt64) : (entry &&& 63).toNat = entry.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod entry.toNat 6

/-- `admit` makes the specification's first two checks. -/
private theorem admit_eq {count : Nat} {seen : List UInt64} {sofar : List Buffer}
    (h : Marks count seen sofar) {size : UInt64} (hs : size.toNat ≤ 64 * count)
    (entry : UInt64) :
    Core.Virtqueue.admit entry size (bits seen entry) =
      if size.toNat ≤ entry.toNat then 1
      else if sofar.any (·.entry == entry.toNat) then 2 else 0 := by
  have hc : (size ≤ entry) = (size.toNat ≤ entry.toNat) := propext UInt64.le_iff_toNat_le
  simp only [Core.Virtqueue.admit, hc]
  split
  · rfl
  · next hlt =>
    have hb : (bits seen entry >>> (entry &&& 63) &&& 1 != 0) =
        sofar.any (·.entry == entry.toNat) := by
      rw [bit64 _ 1 0 rfl, shr_testBit _ (by rw [low6]; omega), low6, bits_eq, Nat.add_zero]
      exact h.met entry.toNat (by omega)
    rw [hb]

/-- `mark` sets the bit of one entry. -/
private theorem mark_eq {count : Nat} {seen : List UInt64} {sofar : List Buffer}
    (h : Marks count seen sofar) {entry : UInt64} (he : entry.toNat < 64 * count)
    {b : Buffer} (hb : b.entry = entry.toNat) :
    Marks count (seen.set (entry / 64).toNat (Core.Virtqueue.mark entry (bits seen entry)))
      (b :: sofar) := by
  refine ⟨by rw [List.length_set]; exact h.length, fun i hi => ?_⟩
  have hp : (entry / 64).toNat = entry.toNat / 64 := by rw [UInt64.toNat_div]; rfl
  rw [hp, List.getElem?_set, List.any_cons, hb, ← h.met i hi]
  by_cases hw : entry.toNat / 64 = i / 64
  · rw [ite_eq_left hw, ite_eq_left (by rw [h.length]; omega), Option.getD_some,
      Core.Virtqueue.mark,
      UInt64.toNat_or, Nat.testBit_or, shl_testBit _ (by rw [low6]; omega), low6, bits_eq, hw,
      Bool.or_comm]
    congr 1
    rw [show (1 : UInt64).toNat = 2 ^ 0 from rfl, Nat.testBit_two_pow, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  · rw [ite_eq_right hw]
    have : (entry.toNat == i) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [this, Bool.false_or]

/-- `check` makes the rest of the specification's checks but the last. -/
private theorem check_eq {count : Nat} {seen : List UInt64} {walk : UInt64} {sofar : List Buffer}
    (h : Keeps count seen walk sofar) (w : UInt64 × UInt64) :
    let d := descriptorOf w
    let after := Core.Virtqueue.check w.2 walk
    if d.indirect then after = 0x8000000000000000
    else if !d.writable && sofar.any (·.writable) then after = 0x8000000000000001
    else if 2 ^ 32 < d.length.toNat + total sofar then after = 0x8000000000000002
    else after.toNat = d.length.toNat + total sofar + 2 ^ 33 * d.writable.toNat := by
  obtain ⟨_, hwr, hin⟩ := flags_eq w
  have hword := h.word
  have hbytes := h.bytes
  have hany : (0x200000000 ≤ walk) = (sofar.any (·.writable) = true) := by
    rw [UInt64.le_iff_toNat_le, hword]
    cases sofar.any (·.writable) <;> simp <;> omega
  have hsum : (w.2 % 0x100000000 + walk % 0x200000000).toNat =
      w.2.toNat % 2 ^ 32 + total sofar := by
    rw [UInt64.toNat_add, UInt64.toNat_mod, UInt64.toNat_mod, hword]
    simp only [UInt64.reduceToNat]
    omega
  have hlong : (0x100000000 < w.2 % 0x100000000 + walk % 0x200000000) =
      (2 ^ 32 < w.2.toNat % 2 ^ 32 + total sofar) := by
    rw [UInt64.lt_iff_toNat_lt, hsum]; rfl
  have hw33 : (w.2 &&& 0x200000000 == 0) = !(descriptorOf w).writable := by
    rw [hwr, ← bit64 w.2 0x200000000 33 rfl, bne, Bool.not_not]
  have hval : (w.2 &&& 0x200000000).toNat = 2 ^ 33 * (descriptorOf w).writable.toNat := by
    rw [hwr, UInt64.toNat_and]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (0x200000000 : UInt64).toNat = 2 ^ 33 from rfl, Nat.testBit_two_pow]
    by_cases hi : 33 = i
    · subst hi
      cases w.2.toNat.testBit 33 <;> decide
    · have : (2 ^ 33 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false hi
      cases w.2.toNat.testBit 33
      · simp [hi]
      · simpa [hi] using this.symm
  simp only [Core.Virtqueue.check, (detail_parts w).1, hin, hany, hlong, hw33,
    bit64 w.2 0x400000000 34 rfl, Bool.decide_eq_true]
  by_cases h0 : w.2.toNat.testBit 34
  · simp [h0]
  by_cases h1 : (!(descriptorOf w).writable && sofar.any (·.writable)) = true
  · simp only [h0, h1, ite_true]; rfl
  by_cases h2 : 2 ^ 32 < w.2.toNat % 2 ^ 32 + total sofar
  · simp only [h0, h1, h2, ite_true]; rfl
  · simp only [h0, h1, h2, ite_false, Bool.false_eq_true]
    rw [UInt64.toNat_add, hsum, hval]
    have : (descriptorOf w).writable.toNat < 2 := by cases (descriptorOf w).writable <;> decide
    omega

private theorem next_eq (w : UInt64 × UInt64) :
    (Core.Virtqueue.next w.2 = 0x10000) = ((descriptorOf w).goesOn = false) ∧
      ((descriptorOf w).goesOn = true →
        (Core.Virtqueue.next w.2).toNat = (descriptorOf w).next.toNat) := by
  have hg := (flags_eq w).1
  have hn := (detail_parts w).2.2
  have hb : (w.2 &&& 0x100000000 == 0) = !(descriptorOf w).goesOn := by
    rw [hg, ← bit64 w.2 0x100000000 32 rfl, bne, Bool.not_not]
  have hd : (w.2 / 0x1000000000000).toNat = (descriptorOf w).next.toNat := by
    rw [hn, UInt64.toNat_div]; rfl
  have hlt := (descriptorOf w).next.toNat_lt
  simp only [Core.Virtqueue.next, hb]
  cases (descriptorOf w).goesOn
  · simp
  · refine ⟨?_, fun _ => hd⟩
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false, eq_iff_iff,
      iff_false]
    intro he
    rw [he] at hd
    simp only [UInt64.reduceToNat] at hd
    omega

/-- The loop is the specification's walk, whatever was read. -/
theorem walkFrom_eq {table : List Line} (o : Ordered (mapOf table)) (hcap : table.length < 65536)
    {count : Nat} {size : UInt64} (hs : size.toNat ≤ 64 * count) (words : Words) :
    ∀ (fuel : Nat) {seen : List UInt64} {walk : UInt64} {sofar : List Buffer} (entry : UInt64),
      Keeps count seen walk sofar →
      (walkFrom table size words fuel seen walk sofar entry).1 =
        Spec.Virtqueue.walkFrom (mapOf table) size.toNat (readsOf words) fuel sofar entry.toNat
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, seen, walk, sofar, entry, h => by
    have hc := check_eq h (words sofar.length entry.toNat)
    obtain ⟨hend, hnext⟩ := next_eq (words sofar.length entry.toNat)
    unfold walkFrom Spec.Virtqueue.walkFrom accept readsOf
    generalize words sofar.length entry.toNat = w at *
    simp only [admit_eq h.marks hs]
    by_cases h1 : size.toNat ≤ entry.toNat
    · simp [h1]
    by_cases h2 : sofar.any (·.entry == entry.toNat)
    · simp [h1, h2]
    simp only [h1, h2, ite_false]
    by_cases h3 : (descriptorOf w).indirect
    · simp only [h3, ite_true] at hc
      simp [hc, h3, reason]
    by_cases h4 : (!(descriptorOf w).writable && sofar.any (·.writable)) = true
    · simp only [h3, h4, ite_true] at hc
      simp only [Bool.false_eq_true, ite_false] at hc
      simp [hc, h3, h4, reason]
    by_cases h5 : 2 ^ 32 < (descriptorOf w).length.toNat + total sofar
    · simp only [h3, h4, h5, ite_true] at hc
      simp only [Bool.false_eq_true, ite_false] at hc
      simp [hc, h3, h4, h5, reason]
    simp only [h3, h4, h5, ite_false, Bool.false_eq_true] at hc ⊢
    have hlen : (w.2 % 0x100000000).toNat = (descriptorOf w).length.toNat := by
      rw [(detail_parts w).1, UInt64.toNat_mod]; rfl
    have hw2 : (descriptorOf w).writable.toNat < 2 := by
      cases (descriptorOf w).writable <;> decide
    have hok : ¬0x8000000000000000 ≤ Core.Virtqueue.check w.2 walk := by
      rw [UInt64.le_iff_toNat_le, hc]
      simp only [UInt64.reduceToNat]
      omega
    have hflag : decide (0x200000000 ≤ Core.Virtqueue.check w.2 walk) =
        (descriptorOf w).writable := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le, hc]
      simp only [UInt64.reduceToNat]
      cases (descriptorOf w).writable <;> simp <;> omega
    rw [ite_eq_right hok, buffer_eq_spec o hcap, hlen]
    change (match resolveRam (mapOf table) ⟨(descriptorOf w).address⟩
      (descriptorOf w).length.toNat with
      | .error _ => _
      | .ok _ => _ : Except Refusal (List Buffer) × Nat).1 = _
    cases resolveRam (mapOf table) ⟨(descriptorOf w).address⟩ (descriptorOf w).length.toNat with
    | error e => rfl
    | ok p =>
      simp only [hflag, hend]
      cases hg : (descriptorOf w).goesOn with
      | false => simp
      | true =>
        simp only [Bool.true_eq_false, ite_false, ite_true]
        rw [← hnext hg]
        refine walkFrom_eq o hcap hs words fuel (Core.Virtqueue.next w.2) ⟨?_, ?_, ?_⟩
        · exact mark_eq h.marks (by omega) rfl
        · rw [hc]
          simp only [total, List.any_cons]
          cases hd : (descriptorOf w).writable with
          | true => simp
          | false =>
            have : sofar.any (·.writable) = false := by simpa [hd] using h4
            simp [this]
        · simp only [total]; omega

/-- **The core's walk is the specification's**, over any table of the guest's memory the
monitor can build and whatever each read of the guest's memory returned. -/
theorem walk_eq_spec {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {count : Nat} {size : UInt64} (hs : size.toNat ≤ 64 * count)
    (words : Words) (head : UInt64) :
    (walk table count size words head).1 =
      Spec.Virtqueue.walk (mapOf table) size.toNat (readsOf words) head.toNat :=
  walkFrom_eq o hcap hs words _ head ⟨marks_nil count, rfl, Nat.zero_le _⟩

/-! ## Bounded work -/

private theorem walkFrom_bounded (table : List Line) {count : Nat} {size : UInt64}
    (hs : size.toNat ≤ 64 * count) (words : Words) :
    ∀ (fuel : Nat) {seen : List UInt64} {walk : UInt64} {sofar : List Buffer} (entry : UInt64),
      Marks count seen sofar → (sofar.map (·.entry)).Nodup →
      (∀ b ∈ sofar, b.entry < size.toNat) →
      let r := walkFrom table size words fuel seen walk sofar entry
      r.2 ≤ size.toNat ∧ ∀ chain, r.1 = .ok chain → r.2 = chain.length
  | fuel, seen, walk, sofar, entry, h, hd, ht => by
    have hlen : ∀ l : List Buffer, (l.map (·.entry)).Nodup → (∀ b ∈ l, b.entry < size.toNat) →
        l.length ≤ size.toNat := by
      intro l hd ht
      rw [← List.length_map (f := (·.entry))]
      refine nodup_length_le size.toNat _ hd fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact ht b hb
    cases fuel with
    | zero => exact ⟨hlen sofar hd ht, fun _ h => nomatch h⟩
    | succ fuel =>
      simp only [walkFrom, admit_eq h hs]
      by_cases h1 : size.toNat ≤ entry.toNat
      · simp only [h1, ite_true]
        exact ⟨hlen sofar hd ht, fun _ h => nomatch h⟩
      by_cases h2 : sofar.any (·.entry == entry.toNat)
      · simp only [h1, h2, ite_true, ite_false]
        exact ⟨hlen sofar hd ht, fun _ h => nomatch h⟩
      simp only [h1, h2, ite_false, Bool.false_eq_true,
        ite_eq_right (show ¬(0 : UInt64) = 1 by decide),
          ite_eq_right (show ¬(0 : UInt64) = 2 by decide)]
      -- One more entry that no other buffer has.
      have more : ∀ b : Buffer, b.entry = entry.toNat →
          ((b :: sofar).map (·.entry)).Nodup ∧ ∀ x ∈ b :: sofar, x.entry < size.toNat := by
        intro b hb
        simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h2
        refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hd⟩, fun x hx => ?_⟩
        · obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
          exact h2 x hx (he.trans hb)
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact ht x hx
      have hone : sofar.length + 1 ≤ size.toNat := by
        obtain ⟨a, b⟩ := more ⟨entry.toNat, ⟨0, 0⟩, 0, false⟩ rfl
        exact hlen _ a b
      split
      · exact ⟨hone, fun _ h => nomatch h⟩
      · split
        · exact ⟨hone, fun _ h => nomatch h⟩
        · split
          · refine ⟨hone, fun chain hc => ?_⟩
            cases hc
            simp
          · refine walkFrom_bounded table hs words fuel _ (mark_eq h (by omega) rfl) ?_ ?_
            · exact (more _ rfl).1
            · exact (more _ rfl).2

/-- **A walk's work is bounded by the queue's size**, whatever the guest does: it reads
at most as many descriptors as the queue has, and one for each buffer it accepts. -/
theorem walk_bounded (table : List Line) {count : Nat} {size : UInt64}
    (hs : size.toNat ≤ 64 * count) (words : Words) (head : UInt64) :
    (walk table count size words head).2 ≤ size.toNat ∧
      ∀ chain, (walk table count size words head).1 = .ok chain →
        (walk table count size words head).2 = chain.length :=
  walkFrom_bounded table hs words _ head (marks_nil count) List.nodup_nil (by simp)

/-! ## The rings -/

/-- What the face keeps of a position. -/
def deviceOf (p : Position) : Device := 
  ⟨.ofNat p.size, p.taken.toUInt64, p.returned.toUInt64, .ofNat (min p.owed 0x10000)⟩

private theorem low16 (w : UInt64) : (w &&& 0xffff).toNat = w.toNat % 2 ^ 16 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 16

private theorem advance_eq (i : UInt16) :
    Core.Virtqueue.advance i.toUInt64 = (i + 1).toUInt64 := by
  rw [← UInt64.toNat_inj, Core.Virtqueue.advance, low16, UInt64.toNat_add, UInt16.toNat_toUInt64,
    UInt16.toNat_toUInt64, UInt16.toNat_add]
  have := i.toNat_lt
  simp only [UInt64.reduceToNat, UInt16.toNat_one]
  omega

private theorem slot_eq {size : Nat} (hs : size < 2 ^ 16) (i : UInt16) :
    (Core.Virtqueue.slot (.ofNat size) i.toUInt64).toNat = slot size i := by
  rw [Core.Virtqueue.slot, UInt64.toNat_mod,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hs (by decide)), UInt16.toNat_toUInt64, slot]

private theorem waiting_eq {size : Nat} (hs : size < 2 ^ 16) (published taken : UInt16) :
    (Core.Virtqueue.waiting (.ofNat size) published.toUInt64 taken.toUInt64).toNat =
      (waiting size published taken).getD 0x10000 ∧
    ∀ n, waiting size published taken = some n → n < 0x10000 := by
  have hp := published.toNat_lt
  have ht := taken.toNat_lt
  have hn : ((published.toUInt64 - taken.toUInt64) &&& 0xffff).toNat =
      (published - taken).toNat := by
    rw [low16, UInt64.toNat_sub, UInt16.toNat_sub, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64]
    omega
  have hz : (UInt64.ofNat size).toNat = size :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hs (by decide))
  simp only [Core.Virtqueue.waiting, waiting, UInt64.le_iff_toNat_le, hn, hz]
  split
  · refine ⟨hn, fun n h => ?_⟩
    cases h
    exact (published - taken).toNat_lt
  · exact ⟨rfl, fun n h => nomatch h⟩

/-- **Taking a chain does what the specification says**, whatever the index, the ring and
the descriptors read as. -/
theorem take_eq_spec {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {count : Nat} {p : Position} (hs : p.size < 2 ^ 16)
    (hc : p.size ≤ 64 * count) (published : UInt16) (heads : Nat → UInt16) (words : Words) :
    (deviceOf p).take table count published heads words =
      (take (mapOf table) p published heads (readsOf words)).map
        fun (chain, p) => (chain, deviceOf p) := by
  obtain ⟨hw, hlt⟩ := waiting_eq hs published p.taken
  have hz : (UInt64.ofNat p.size).toNat = p.size :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hs (by decide))
  have ha : ∀ k : UInt64, (Core.Virtqueue.waiting (.ofNat p.size) published.toUInt64
      p.taken.toUInt64 = k) = ((waiting p.size published p.taken).getD 0x10000 = k.toNat) := by
    intro k
    rw [← hw, UInt64.toNat_inj]
  simp only [Device.take, deviceOf, take, ha]
  cases hn : waiting p.size published p.taken with
  | none => rfl
  | some n =>
    have := hlt n hn
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Option.getD_some, slot_eq hs, walk_eq_spec o hcap (hz.symm ▸ hc), hz,
        UInt16.toNat_toUInt64, advance_eq]
      rw [ite_eq_right (by simp), ite_eq_right (by simpa using Nat.ne_of_lt this)]
      cases Spec.Virtqueue.walk (mapOf table) p.size (readsOf words)
        (heads (slot p.size p.taken)).toNat <;> rfl

private theorem owed_toNat (n : Nat) : (UInt64.ofNat (min n 0x10000)).toNat = min n 0x10000 :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))

private theorem owe_eq (n : Nat) : Core.Virtqueue.owe (.ofNat (min n 0x10000)) =
    .ofNat (min (n + 1) 0x10000) := by
  rw [← UInt64.toNat_inj, owed_toNat, Core.Virtqueue.owe]
  simp only [UInt64.lt_iff_toNat_lt, owed_toNat]
  split <;> simp only [UInt64.toNat_add, owed_toNat, UInt64.reduceToNat] at * <;> omega

/-- Giving a chain back writes what the specification says. -/
theorem give_eq_spec {p : Position} (hs : p.size < 2 ^ 16) (head : UInt16) (written : UInt32) :
    let (place, element, index, d) := (deviceOf p).give head written
    let (r, p) := give p head.toNat written
    place.toNat = r.place ∧ element.toNat = r.element ∧ index = r.index.toUInt64 ∧
      d = deviceOf p := by
  have hh := head.toNat_lt
  have hw := written.toNat_lt
  refine ⟨slot_eq hs p.returned, ?_, advance_eq p.returned, ?_⟩
  · simp only [Core.Virtqueue.element, UInt64.toNat_add, UInt64.toNat_mul,
      UInt16.toNat_toUInt64, UInt32.toNat_toUInt64, UInt64.reduceToNat]
    omega
  · simp only [deviceOf, advance_eq, owe_eq]

/-- **The driver is interrupted when the specification says**, whatever was read of its
wish and however many chains were given back. -/
theorem signal_eq_spec (p : Position) (named : Bool) (asked : UInt16) :
    (deviceOf p).signal named asked =
      let (told, p) := signal p (if named then .index asked else .flags asked)
      (told, deviceOf p) := by
  have ho := owed_toNat p.owed
  have ha := asked.toNat_lt
  have hg := p.returned.toNat_lt
  cases named with
  | false =>
    have hz : (UInt64.ofNat (min p.owed 0x10000) == 0) = decide (p.owed = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ho]
      simp only [UInt64.reduceToNat]; omega
    have hb : ((asked.toUInt64 &&& 1) ^^^ 1 != 0) = (asked &&& 1 == 0) := by
      have h1 : (asked.toUInt64 &&& 1).toNat = asked.toNat % 2 := by
        rw [UInt64.toNat_and, UInt16.toNat_toUInt64]; exact Nat.and_one_is_mod _
      have h2 : (asked &&& 1).toNat = asked.toNat % 2 := by
        rw [UInt16.toNat_and]; exact Nat.and_one_is_mod _
      rcases Nat.mod_two_eq_zero_or_one asked.toNat with h | h
      · rw [show asked.toUInt64 &&& 1 = 0 from UInt64.toNat_inj.mp (h1.trans h),
          show asked &&& 1 = 0 from UInt16.toNat_inj.mp (h2.trans h)]; rfl
      · rw [show asked.toUInt64 &&& 1 = 1 from UInt64.toNat_inj.mp (h1.trans h),
          show asked &&& 1 = 1 from UInt16.toNat_inj.mp (h2.trans h)]; rfl
    simp only [Device.signal, deviceOf, Core.Virtqueue.signal, signal, hz, Bool.false_eq_true,
      ite_false, beq_self_eq_true, ite_true]
    by_cases h : p.owed = 0
    · simp [h]
    · simp [h, Nat.pos_of_ne_zero h, hb]
  | true =>
    -- Past 2^16 the core's count stands still, and then every index has been passed.
    have hn : (((asked.toUInt64 - (p.returned.toUInt64 - .ofNat (min p.owed 0x10000))) &&&
        0xffff).toNat < min p.owed 0x10000) =
          ((asked - (p.returned - .ofNat p.owed)).toNat < p.owed) := by
      have hl := (asked - (p.returned - .ofNat p.owed)).toNat_lt
      rw [low16]
      by_cases h : p.owed ≤ 0x10000
      · rw [Nat.min_eq_left h] at ho ⊢
        simp only [UInt64.toNat_sub, UInt16.toNat_sub, UInt16.toNat_toUInt64, ho,
          UInt16.toNat_ofNat']
        congr 1
        omega
      · rw [Nat.min_eq_right (by omega)]
        exact propext ⟨fun _ => by omega, fun _ => Nat.mod_lt _ (by decide)⟩
    simp only [Device.signal, deviceOf, Core.Virtqueue.signal, signal, ite_true,
      show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false,
      UInt64.lt_iff_toNat_lt, ho, hn]
    refine Prod.ext ?_ rfl
    by_cases h : (asked - (p.returned - .ofNat p.owed)).toNat < p.owed
    · simp only [h, ite_true, decide_true]; rfl
    · simp only [h, ite_false, decide_false]; rfl

end Odo.Refinement.Virtqueue
