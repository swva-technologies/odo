-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Impl
import Odo.Distributor.Spec
import Odo.Lanes.Refinement

/-!
# The distributor core's bits, and its register map

What the core's shifts and masks do to a single bit, and that `register` names
the register the specification names.  Below 4096 that is decided by trying every
offset and width; above, both say reserved.
-/

namespace Odo.Refinement.Distributor

open Odo.Spec.Decode (Width)
open Odo.Spec.Distributor
open Odo.Spec.Lanes
open Odo.Core.Distributor (part)

/-! ## Bits -/

/-- A bit of a field. -/
theorem lane_testBit (bits v i j : Nat) :
    (lane bits v i).testBit j = (decide (j < bits) && v.testBit (bits * i + j)) := by
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-- A field of one bit. -/
theorem lane_one (v i : Nat) : lane 1 v i = (v.testBit i).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_testBit]
  cases j with
  | zero => cases h : v.testBit i <;> simp [h]
  | succ j => cases h : v.testBit i <;> simp [Nat.testBit_succ]

/-- A register is known by its fields. -/
theorem pack_eq (bits : Nat) : ∀ (count v : Nat) (f : Nat → Nat), v < 2 ^ (bits * count) →
    (∀ i < count, lane bits v i = f i % 2 ^ bits) → pack bits count f = v
  | 0, v, _, h, _ => by simp at h; simp [pack, h]
  | count + 1, v, f, h, hf => by
    have h0 := hf 0 (Nat.succ_pos _)
    have ih := pack_eq bits count (v / 2 ^ bits) (fun i => f (i + 1))
      (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact h)
      (fun i hi => by
        rw [← hf (i + 1) (Nat.succ_lt_succ hi)]
        simp only [lane, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm bits])
    simp only [lane, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [pack, ih, ← h0, Nat.mod_add_div]

/-- Fields that are all zero make zero. -/
theorem pack_zero (bits : Nat) : ∀ count, pack bits count (fun _ => 0) = 0
  | 0 => rfl
  | count + 1 => by rw [pack, pack_zero bits count]; simp

/-- A number below `2 ^ n` has no bit from there. -/
theorem lt_of_bits {v n : Nat} (h : ∀ i, n ≤ i → v.testBit i = false) : v < 2 ^ n :=
  Nat.lt_pow_two_of_testBit v h

/-- A bit of a word shifted left. -/
theorem shl_testBit (a : UInt64) {s : UInt64} (hs : s.toNat < 64) (i : Nat) :
    (a <<< s).toNat.testBit i =
      (decide (i < 64) && decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Bool.and_assoc]

/-- A bit of a word shifted right. -/
theorem shr_testBit (a : UInt64) {s : UInt64} (hs : s.toNat < 64) (i : Nat) :
    (a >>> s).toNat.testBit i = a.toNat.testBit (s.toNat + i) := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.testBit_shiftRight]

/-- A word has 64 bits. -/
theorem testBit_64 (a : UInt64) {i : Nat} (hi : 64 ≤ i) : a.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) hi))

/-- A bit of the complement. -/
theorem not_testBit (a : UInt64) (i : Nat) :
    (a ^^^ 0xffffffffffffffff).toNat.testBit i = (decide (i < 64) && !a.toNat.testBit i) := by
  by_cases h : i < 64
  · have : (0xffffffffffffffff : UInt64).toNat.testBit i = true := by
      have : ∀ i : Fin 64, (0xffffffffffffffff : UInt64).toNat.testBit i = true := by decide
      exact this ⟨i, h⟩
    rw [UInt64.toNat_xor, Nat.testBit_xor, this]; simp [h]
  · rw [testBit_64 _ (by omega)]; simp [h]

/-- A byte is not zero if one of its bits is set. -/
theorem lane_ne_zero (v j : Nat) :
    (lane 8 v j != 0) = (v.testBit (8 * j) || v.testBit (8 * j + 1) || v.testBit (8 * j + 2) ||
      v.testBit (8 * j + 3) || v.testBit (8 * j + 4) || v.testBit (8 * j + 5) ||
      v.testBit (8 * j + 6) || v.testBit (8 * j + 7)) := by
  have h := fun k => lane_testBit 8 v j k
  have hlt := lane_lt 8 v j
  generalize lane 8 v j = x at *
  have key : ∀ x : Fin 256, (x.val != 0) = (x.val.testBit 0 || x.val.testBit 1 ||
      x.val.testBit 2 || x.val.testBit 3 || x.val.testBit 4 || x.val.testBit 5 ||
      x.val.testBit 6 || x.val.testBit 7) := by decide +kernel
  have := key ⟨x, hlt⟩
  simp only [h] at this
  simpa using this

open Odo.Core.Distributor (occupied spread gather four)

/-- One step of a gathering shift: right, over itself, and masked. -/
theorem right_testBit (x s m : UInt64) (hs : s.toNat < 64) (i : Nat) :
    ((x ||| x >>> s) &&& m).toNat.testBit i =
      ((x.toNat.testBit i || x.toNat.testBit (s.toNat + i)) &&
        decide (m.toNat / 2 ^ i % 2 = 1)) := by
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or, shr_testBit _ hs,
    ← Nat.testBit_eq_decide_div_mod_eq]

/-- The same step without its mask. -/
theorem right_testBit' (x s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (x ||| x >>> s).toNat.testBit i = (x.toNat.testBit i || x.toNat.testBit (s.toNat + i)) := by
  rw [UInt64.toNat_or, Nat.testBit_or, shr_testBit _ hs]

/-- `occupied` has a bit for each byte that is not zero. -/
theorem occupied_testBit (x : UInt64) (j : Nat) :
    (occupied x).toNat.testBit j = (decide (j < 8) && (lane 8 x.toNat j != 0)) := by
  by_cases h : j < 8
  · rw [lane_ne_zero]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    unfold occupied
    simp only
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
      (simp only [right_testBit _ _ _ (show (28 : UInt64).toNat < 64 by decide),
        right_testBit _ _ _ (show (14 : UInt64).toNat < 64 by decide),
        right_testBit _ _ _ (show (7 : UInt64).toNat < 64 by decide),
        right_testBit _ _ _ (show (1 : UInt64).toNat < 64 by decide),
        right_testBit' _ _ (show (2 : UInt64).toNat < 64 by decide),
        right_testBit' _ _ (show (4 : UInt64).toNat < 64 by decide),
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceEqDiff, Nat.reduceLT, decide_true, decide_false, Bool.and_true,
        Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and]
       ac_rfl)
  · have : (0xff : UInt64).toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (0xff : UInt64).toNat < 2 ^ 8 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    unfold occupied
    rw [UInt64.toNat_and, Nat.testBit_and, this]
    simp [h]

/-- One step of a spreading shift: left, over itself, and masked. -/
theorem left_testBit (x s m : UInt64) (hs : s.toNat < 64) (hm : m.toNat < 2 ^ 32)
    (i : Nat) :
    ((x ||| x <<< s) &&& m).toNat.testBit i =
      ((x.toNat.testBit i || (decide (s.toNat ≤ i) && x.toNat.testBit (i - s.toNat))) &&
        decide (m.toNat / 2 ^ i % 2 = 1)) := by
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or, shl_testBit _ hs,
    ← Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 64
  · simp [hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

/-- A bit under a constant mask. -/
theorem mask_testBit (x m : UInt64) (i : Nat) :
    (x &&& m).toNat.testBit i = (x.toNat.testBit i && decide (m.toNat / 2 ^ i % 2 = 1)) := by
  rw [UInt64.toNat_and, Nat.testBit_and, ← Nat.testBit_eq_decide_div_mod_eq]

/-- A mask bounds what is under it. -/
theorem below (x : UInt64) {m : UInt64} {n : Nat} (hm : m.toNat < 2 ^ n) :
    (x &&& m).toNat < 2 ^ n := by
  rw [UInt64.toNat_and]; exact Nat.and_lt_two_pow _ hm

/-- `spread` makes each bit the upper one of two. -/
theorem spread_testBit (x : UInt64) (i : Nat) (hi : i < 16) :
    lane 2 (spread x).toNat i = if x.toNat.testBit i then 2 else 0 := by
  have h0 : (spread x).toNat.testBit (2 * i) = false := by
    unfold spread
    simp only
    rw [shl_testBit _ (by decide)]
    by_cases hz : i = 0
    · subst hz; rfl
    · rw [left_testBit _ _ _ (by decide) (by decide)]
      have : ∀ i : Fin 16, i.val ≠ 0 → decide ((0x55555555 : UInt64).toNat /
          2 ^ (2 * i.val - (1 : UInt64).toNat) % 2 = 1) = false := by decide +kernel
      rw [this ⟨i, hi⟩ hz]; simp
  have h1 : (spread x).toNat.testBit (2 * i + 1) = x.toNat.testBit i := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    unfold spread
    simp only
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [left_testBit _ _ _ (show (8 : UInt64).toNat < 64 by decide) (show
          (0x00ff00ff : UInt64).toNat < 2 ^ 32 by decide),
        left_testBit _ _ _ (show (4 : UInt64).toNat < 64 by decide) (show
          (0x0f0f0f0f : UInt64).toNat < 2 ^ 32 by decide),
        left_testBit _ _ _ (show (2 : UInt64).toNat < 64 by decide) (show
          (0x33333333 : UInt64).toNat < 2 ^ 32 by decide),
        left_testBit _ _ _ (show (1 : UInt64).toNat < 64 by decide) (show
          (0x55555555 : UInt64).toNat < 2 ^ 32 by decide),
        shl_testBit _ (show (1 : UInt64).toNat < 64 by decide), mask_testBit,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff,
        decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or,
        Bool.true_and, Bool.false_and]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_testBit]
  match j with
  | 0 => rw [Nat.add_zero, h0]; split <;> rfl
  | 1 => rw [h1]; cases x.toNat.testBit i <;> rfl
  | j + 2 =>
    rw [show decide (j + 2 < 2) = false by simp]
    split <;> simp [Nat.testBit_succ]

/-- It fits a register. -/
theorem spread_lt (x : UInt64) : (spread x).toNat < 2 ^ 32 := by
  apply lt_of_bits
  intro i hi
  unfold spread
  simp only
  rw [shl_testBit _ (by decide), Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (below _ (n := 31) (by decide)) (Nat.pow_le_pow_right (by decide)
      (by simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)))]
  simp

/-- `gather` takes the upper bit of each two. -/
theorem gather_testBit (x : UInt64) (i : Nat) :
    (gather x).toNat.testBit i = (decide (i < 16) && x.toNat.testBit (2 * i + 1)) := by
  by_cases hi : i < 16
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    unfold gather
    simp only
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [right_testBit _ _ _ (show (8 : UInt64).toNat < 64 by decide),
        right_testBit _ _ _ (show (4 : UInt64).toNat < 64 by decide),
        right_testBit _ _ _ (show (2 : UInt64).toNat < 64 by decide),
        right_testBit _ _ _ (show (1 : UInt64).toNat < 64 by decide), mask_testBit,
        shr_testBit _ (show (1 : UInt64).toNat < 64 by decide),
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceEqDiff, Nat.reduceLT, decide_true, decide_false, Bool.and_true,
        Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and]
  · unfold gather
    simp only
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (below _ (n := 16) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]

/-! ## The register map -/

/-- The width whose accesses have this many bytes. -/
noncomputable def widthOf (bytes : UInt64) : Width :=
  if bytes = 1 then .byte else if bytes = 2 then .half else if bytes = 4 then .word else .double

/-- What a code says of a register: its kind, whether it sets, its block, the
word of the bank, the first interrupt's place in the block, and the bytes. -/
noncomputable def says (c kind set first word place bytes : UInt64) : Bool :=
  part c 0 == kind && part c 1 == set && part c 2 == first / 32 && part c 3 == word &&
    part c 4 == place && part c 5 == bytes && first % 32 == place && first < 1024

/-- Whether a code is that of this register, reached by an access of `bytes` bytes. -/
noncomputable def describes (c bytes : UInt64) : Option Register → Bool
  | none => c == 0
  | some .control => part c 0 == 1
  | some .type => part c 0 == 2
  | some .implementer => part c 0 == 3
  | some (.enable set first) =>
    says c 4 (if set then 1 else 0) (.ofNat first) 0 0 4 && first < 1024
  | some (.pending set first) =>
    says c 5 (if set then 1 else 0) (.ofNat first) 1 0 4 && first < 1024
  | some (.active set first) =>
    says c 6 (if set then 1 else 0) (.ofNat first) 3 0 4 && first < 1024
  | some (.priority first count) =>
    says c 7 0 (.ofNat first) (.ofNat (5 + first % 32 / 8)) (.ofNat (first % 32)) bytes &&
      first < 1024 && count == bytes.toNat && (count == 1 || count == 4 && first % 4 == 0)
  | some (.targets first count) =>
    says c 8 0 (.ofNat first) (.ofNat (9 + first % 32 / 8)) (.ofNat (first % 32)) bytes &&
      first < 1024 && count == bytes.toNat && (count == 1 || count == 4 && first % 4 == 0)
  | some (.configuration first) =>
    says c 9 0 (.ofNat first) 4 (.ofNat (first % 32)) 4 && first < 1024 && first % 16 == 0
  | some .generate => part c 0 == 10
  | some (.sgiPending set first count) =>
    says c 11 (if set then 1 else 0) (.ofNat first) (.ofNat (9 + first % 32 / 8))
        (.ofNat (first % 32)) bytes &&
      first < 16 && count == bytes.toNat && (count == 1 || count == 4 && first % 4 == 0)

/-- Every offset of the register frame, at every width.  Stated with `List.all`, which the
kernel evaluates much faster than a decision of `∀`. -/
theorem register_near : ((List.range 4096).all fun o => ([1, 2, 4, 8] : List UInt64).all fun b =>
    describes (Core.Distributor.register (.ofNat o) b) b
      (Register.ofAccess? o (widthOf b))) = true := by decide +kernel

/-- `register` names the register that the specification names, or is 0 if the access is
reserved. -/
theorem register_describes (offset : UInt64) {b : UInt64}
    (hb : b ∈ ([1, 2, 4, 8] : List UInt64)) :
    describes (Core.Distributor.register offset b) b
      (Register.ofAccess? offset.toNat (widthOf b)) = true := by
  by_cases h : offset.toNat < 4096
  · have := List.all_eq_true.mp (List.all_eq_true.mp register_near _ (List.mem_range.mpr h)) b hb
    simpa only [UInt64.ofNat_toNat] using this
  · have hr : Core.Distributor.register offset b = 0 := by
      have ge : ∀ c : UInt64, c.toNat ≤ 4096 → ¬ offset < c := by
        intro c hc; rw [UInt64.lt_iff_toNat_lt]; omega
      have ne : (offset == 0xf00) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e; exact h (by decide)
      unfold Core.Distributor.register
      simp only [ge 0x400 (by decide), ge 0x800 (by decide), ge 0xc00 (by decide),
        ge 0xd00 (by decide), ge 0xf30 (by decide), ne, ite_false, decide_false, Bool.and_false,
        Bool.false_eq_true]
    have hs : Register.ofAccess? offset.toNat (widthOf b) = none := by
      have hw : Register.ofWord? offset.toNat = none := by
        unfold Register.ofWord?
        repeat (rw [ite_eq_right (by omega)])
      have hbs : ∀ c, Register.ofBytes? offset.toNat c = none := by
        intro c; unfold Register.ofBytes?
        repeat (rw [ite_eq_right (by omega)])
      unfold Register.ofAccess?
      split <;> simp [hw, hbs]
    rw [hr, hs]; rfl

/-- Two words are equal if their numbers are. -/
theorem beq_toNat (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  rw [show (a == b) = decide (a = b) from rfl]
  exact decide_eq_decide.mpr UInt64.toNat_inj.symm

/-- Bits cleared from a word. -/
theorem clear_testBit (w x : UInt64) (i : Nat) :
    (w &&& (x ^^^ 0xffffffffffffffff)).toNat.testBit i =
      (w.toNat.testBit i && !x.toNat.testBit i) := by
  rw [UInt64.toNat_and, Nat.testBit_and, not_testBit]
  by_cases h : i < 64
  · simp [h]
  · rw [testBit_64 w (by omega)]; simp

/-- Bits set in a word. -/
theorem or_testBit (w x : UInt64) (i : Nat) :
    (w ||| x).toNat.testBit i = (w.toNat.testBit i || x.toNat.testBit i) := by
  rw [UInt64.toNat_or, Nat.testBit_or]

/-- The bits of 1. -/
theorem one_testBit (k : Nat) : Nat.testBit 1 k = decide (k = 0) := by
  cases k <;> simp [Nat.testBit_succ]

/-- `put` changes one bit. -/
theorem put_testBit (w : UInt64) {i v : UInt64} (hi : i.toNat < 64) (hv : v = 0 ∨ v = 1)
    (j : Nat) : (Core.Distributor.put w i v).toNat.testBit j =
      if j = i.toNat then decide (v = 1) else w.toNat.testBit j := by
  unfold Core.Distributor.put
  rw [or_testBit, clear_testBit, shl_testBit _ hi, shl_testBit _ hi]
  by_cases h : j = i.toNat
  · subst h
    rcases hv with h | h <;> subst h <;> simp [hi]
  · rw [ite_eq_right h]
    by_cases hle : i.toNat ≤ j
    · have : j - i.toNat ≠ 0 := by omega
      rcases hv with h | h <;> subst h <;> simp [one_testBit, this]
    · simp [hle]

/-- One sender removed from the senders. -/
theorem clear_bit (x source : Nat) (j : Nat) :
    (x ^^^ (x &&& 2 ^ source)).testBit j = (x.testBit j && decide (j ≠ source)) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : j = source
  · subst h; simp
  · simp [h, Ne.symm h]

end Odo.Refinement.Distributor
