-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Core.Decode
import Odo.Spec.Decode

/-!
# Data-abort syndrome: the core meets its specification

`decode_eq_spec` says that the word the core answers with, read by `unpack`,
is the specification's answer for every one of the 2^64 syndromes.
-/

namespace Odo.Refinement.Decode

open Odo.Spec.Decode

/-- The fault status a class and a level stand for (bits 5:2 and 1:0 of the
answer). -/
def statusOf (faultClass level : Nat) : Status :=
  match faultClass with
  | 0 => .addressSize level
  | 1 => .translation level
  | 2 => .accessFlag level
  | 3 => .permission level
  | 4 => .externalAbort
  | 5 => .externalAbortOnWalk level
  | 6 => .alignment
  | _ => .other

/-- Reads the core's answer word, by the layout `Odo.Core.Decode` states. -/
def unpack (w : UInt64) : Option DataAbort :=
  if flag w 25 then
    some {
      access := access? w
      write := flag w 6
      onGuestWalk := flag w 7
      cacheMaintenance := flag w 8
      status := statusOf (field w 2 4) (field w 0 2)
    }
  else none

theorem field_or (a b : UInt64) (lo n : Nat) :
    field (a ||| b) lo n = field a lo n ||| field b lo n := by
  simp only [field, UInt64.toNat_or, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib,
    Nat.or_mod_two_pow]

theorem field_and (a b : UInt64) (lo n : Nat) :
    field (a &&& b) lo n = field a lo n &&& field b lo n := by
  simp only [field, UInt64.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

/-- Masking a field with all ones keeps it. -/
theorem field_and_ones (w : UInt64) (lo n : Nat) :
    field w lo n &&& (2 ^ n - 1) = field w lo n := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (field_lt w lo n)]

/-- The core's shift and mask is the specification's field. -/
theorem class_eq (esr : UInt64) :
    ((esr >>> 26) &&& 0x3f == 0x24) = decide (field esr 26 6 = dataAbortLowerEl) := by
  have h : ((esr >>> 26) &&& 0x3f).toNat = field esr 26 6 := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, field]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 6).trans (by rw [Nat.shiftRight_eq_div_pow]; rfl)
  rw [← h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]
  rfl

/-- The core's fault classification, over every status code: it fits in bits
5:0 and stands for the specification's status. -/
theorem status_table : ∀ c : Fin 64,
    (Core.Decode.status (UInt64.ofNat c)).toNat < 64 ∧
      statusOf (field (Core.Decode.status (UInt64.ofNat c)) 2 4)
        (field (Core.Decode.status (UInt64.ofNat c)) 0 2) = Status.ofDfsc c := by
  decide

/-- `status_table` for the code the core reads from a syndrome. -/
theorem status_eq (esr : UInt64) :
    (Core.Decode.status (esr &&& 0x3f)).toNat < 64 ∧
      statusOf (field (Core.Decode.status (esr &&& 0x3f)) 2 4)
        (field (Core.Decode.status (esr &&& 0x3f)) 0 2) = Status.ofDfsc (field esr 0 6) := by
  have h : esr &&& 0x3f = UInt64.ofNat (field esr 0 6) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat_of_lt'
      (Nat.lt_trans (field_lt esr 0 6) (by decide))]
    simp only [field, Nat.pow_zero, Nat.div_one]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [h]
  exact status_table ⟨field esr 0 6, field_lt esr 0 6⟩

/-- Every field at bit 6 or above of a word below 64 is 0. -/
theorem field_high {w : UInt64} (h : w.toNat < 64) {lo : Nat} (hlo : 6 ≤ lo) (n : Nat) :
    field w lo n = 0 := by
  have : 2 ^ 6 ≤ 2 ^ lo := Nat.pow_le_pow_right (by decide) hlo
  rw [field, Nat.div_eq_of_lt (by omega), Nat.zero_mod]

/-- Equality of words, on their numbers. -/
theorem word_eq_iff (w c : UInt64) : (w == c) = decide (w.toNat = c.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toNat_inj]

/-- A flag is the bit at its position. -/
theorem flag_eq_testBit (w : UInt64) (i : Nat) : flag w i = w.toNat.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; rfl

/-- Masking a number with one bit leaves nothing exactly when it is clear. -/
theorem and_bit_eq_zero_iff (n i : Nat) : n &&& 2 ^ i = 0 ↔ n.testBit i = false := by
  constructor
  · intro h
    simpa [Nat.testBit_two_pow_self] using congrArg (·.testBit i) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i = j
    · subst hj; simp [h]
    · simp [Nat.testBit_two_pow_of_ne hj]

/-- The core's test of bit 24 is the specification's flag. -/
theorem valid_eq (esr : UInt64) : (esr &&& 0x1000000 == 0) = !flag esr 24 := by
  rw [flag_eq_testBit, Bool.eq_iff_iff, beq_iff_eq, Bool.not_eq_true', ← UInt64.toNat_inj,
    UInt64.toNat_and]
  exact and_bit_eq_zero_iff esr.toNat 24

/-- A field the mask keeps whole. -/
theorem field_kept {m : UInt64} {lo n : Nat} (h : field m lo n = 2 ^ n - 1) (w : UInt64) :
    field (w &&& m) lo n = field w lo n := by
  rw [field_and, h, field_and_ones]

/-- A field the mask clears. -/
theorem field_cleared {m : UInt64} {lo n : Nat} (h : field m lo n = 0) (w : UInt64) :
    field (w &&& m) lo n = 0 := by
  rw [field_and, h, Nat.and_zero]

/-- The fields of an answer word: a marker, the kept bits and the status. -/
theorem answer_field (a b : UInt64) {st : UInt64} (h : st.toNat < 64) {lo : Nat} (hlo : 6 ≤ lo)
    (n : Nat) : field (a ||| b ||| st) lo n = field a lo n ||| field b lo n := by
  rw [field_or, field_or, field_high h hlo, Nat.or_zero]

/-- The fields below bit 6 come from the status alone. -/
theorem answer_low {a b st : UInt64} {lo n : Nat} (ha : field a lo n = 0)
    (hb : field b lo n = 0) : field (a ||| b ||| st) lo n = field st lo n := by
  rw [field_or, field_or, ha, hb, Nat.zero_or, Nat.zero_or]

/-- What `unpack` reads from an answer word built with the mask `m`, when `m`
keeps bits 8:6 and clears bits 25 and 5:0. -/
theorem unpack_answer (esr : UInt64) {m st : UInt64} (hst : st.toNat < 64)
    (h25 : field m 25 1 = 0) (h8 : field m 8 1 = 1) (h7 : field m 7 1 = 1)
    (h6 : field m 6 1 = 1) (hc : field m 2 4 = 0) (hl : field m 0 2 = 0) :
    unpack (0x2000000 ||| (esr &&& m) ||| st) = some {
      access := access? (0x2000000 ||| (esr &&& m) ||| st)
      write := flag esr 6
      onGuestWalk := flag esr 7
      cacheMaintenance := flag esr 8
      status := statusOf (field st 2 4) (field st 0 2) } := by
  have hv : flag (0x2000000 ||| (esr &&& m) ||| st) 25 = true := by
    rw [flag, answer_field _ _ hst (by decide), field_cleared h25]; rfl
  have hb : ∀ i, 6 ≤ i → field 0x2000000 i 1 = 0 → field m i 1 = 1 →
      flag (0x2000000 ||| (esr &&& m) ||| st) i = flag esr i := by
    intro i hi h0 h1
    rw [flag, answer_field _ _ hst hi, h0, field_kept h1, Nat.zero_or, flag]
  rw [unpack, ite_eq_left hv, hb 6 (by decide) (by decide) h6, hb 7 (by decide) (by decide) h7,
    hb 8 (by decide) (by decide) h8, answer_low (by decide) (field_cleared hc esr),
    answer_low (by decide) (field_cleared hl esr)]

/-- **Refinement.**  The core answers with the specification's decoding. -/
theorem decode_eq_spec (esr : UInt64) :
    unpack (Core.Decode.decode esr) = Spec.Decode.decode esr := by
  unfold Core.Decode.decode Spec.Decode.decode
  rw [class_eq]
  by_cases hc : field esr 26 6 = dataAbortLowerEl
  · obtain ⟨hlt, hst⟩ := status_eq esr
    simp only [hc, decide_true, ite_true, valid_eq]
    generalize Core.Decode.status (esr &&& 0x3f) = st at hlt hst ⊢
    cases hv : flag esr 24
    · simp only [Bool.not_false, ite_true]
      rw [unpack_answer esr hlt (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hst]
      have h24 : flag (0x2000000 ||| (esr &&& 0x1c0) ||| st) 24 = false := by
        rw [flag, answer_field _ _ hlt (by decide), field_cleared (by decide)]; rfl
      simp only [access?, h24, hv, Bool.false_eq_true, ite_false]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [unpack_answer esr hlt (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hst]
      have hk : ∀ lo n, 6 ≤ lo → field 0x2000000 lo n = 0 →
          field 0x1ffc1c0 lo n = 2 ^ n - 1 →
          field (0x2000000 ||| (esr &&& 0x1ffc1c0) ||| st) lo n = field esr lo n := by
        intro lo n hlo h0 h1
        rw [answer_field _ _ hlt hlo, h0, field_kept h1, Nat.zero_or]
      simp only [access?, flag, hk 24 1 (by decide) (by decide) (by decide),
        hk 22 2 (by decide) (by decide) (by decide), hk 21 1 (by decide) (by decide) (by decide),
        hk 16 5 (by decide) (by decide) (by decide), hk 15 1 (by decide) (by decide) (by decide),
        hk 14 1 (by decide) (by decide) (by decide)]
      rfl
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    rfl

/-- The bits the answer depends on: the exception class and the fields the
specification lists. -/
def relevant : UInt64 := 0xfdffc1ff

/-- The core ignores every other bit, reserved ones and 63:32 among them. -/
theorem decode_ignores (esr : UInt64) :
    Core.Decode.decode (esr &&& relevant) = Core.Decode.decode esr := by
  have h : ∀ m : UInt64, relevant &&& m = m → esr &&& relevant &&& m = esr &&& m := by
    intro m hm; rw [UInt64.and_assoc, hm]
  have hs : ((esr &&& relevant) >>> (26 : UInt64)) &&& (0x3f : UInt64) =
      (esr >>> (26 : UInt64)) &&& (0x3f : UInt64) := by
    rw [UInt64.shiftRight_and, UInt64.and_assoc]; rfl
  have hk : ∀ b : Bool, esr &&& relevant &&& (if b then 0x1c0 else 0x1ffc1c0) =
      esr &&& (if b then 0x1c0 else 0x1ffc1c0) := by
    intro b; cases b <;> exact h _ (by decide)
  unfold Core.Decode.decode
  simp only [hs, h 0x1000000 (by decide), h 0x3f (by decide), hk]

/-- The word a width is passed as. -/
def sizeWord : Width → UInt64
  | .byte => 0
  | .half => 1
  | .word => 2
  | .double => 3

/-- A value of `n` bits filled up to 64 by its sign or by zeros, with masks as the core
has them: `m` is the low `n` bits and `s` the highest of those. -/
theorem filled_eq (value m s : UInt64) (signed : Bool) {n : Nat} (hn : 0 < n ∧ n ≤ 64)
    (hm : ∀ i < 64, m.toBitVec.getLsbD i = decide (i < n)) (hs : s.toNat = 2 ^ (n - 1)) :
    (if signed && value &&& s != 0 then (value &&& m) ||| ~~~m else value &&& m).toBitVec =
      if signed then (value.toBitVec.setWidth n).signExtend 64
      else (value.toBitVec.setWidth n).setWidth 64 := by
  have ht : (value &&& s != 0) = value.toBitVec.getLsbD (n - 1) := by
    have h := and_bit_eq_zero_iff value.toNat (n - 1)
    rw [← hs, ← UInt64.toNat_and] at h
    rw [bne, word_eq_iff, BitVec.getLsbD, UInt64.toNat_toBitVec]
    cases hb : value.toNat.testBit (n - 1)
    · simp [h.mpr hb]
    · have : ¬(value &&& s).toNat = 0 := fun hz => by rw [h.mp hz] at hb; cases hb
      simp only [UInt64.toNat_ofNat, Nat.zero_mod, this, decide_false, Bool.not_false]
  have hmsb : (value.toBitVec.setWidth n).msb = value.toBitVec.getLsbD (n - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth,
      decide_eq_true (Nat.sub_lt hn.1 Nat.one_pos), Bool.true_and]
  rw [ht]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmi := hm i hi
  cases signed <;> cases hb : value.toBitVec.getLsbD (n - 1) <;> by_cases h : i < n <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
      UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_setWidth, hmsb, hmi, h, hi, hb, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.not_true, Bool.not_false]

/-- The same value, used at 64 bits or cut to 32. -/
theorem used_eq (value m s : UInt64) (signed wide : Bool) {n : Nat} (hn : 0 < n ∧ n ≤ 64)
    (hm : ∀ i < 64, m.toBitVec.getLsbD i = decide (i < n)) (hs : s.toNat = 2 ^ (n - 1)) :
    let filled := if signed && value &&& s != 0 then (value &&& m) ||| ~~~m else value &&& m
    let moved := value.toBitVec.setWidth n
    (if wide then filled else filled &&& 0xffffffff).toBitVec =
      (if signed then moved.signExtend (if wide then 64 else 32)
        else moved.setWidth (if wide then 64 else 32)).setWidth 64 := by
  intro filled moved
  have h : filled.toBitVec = if signed then moved.signExtend 64 else moved.setWidth 64 :=
    filled_eq value m s signed hn hm hs
  have ones : ∀ i : Fin 64, (0xffffffff : UInt64).toBitVec.getLsbD i = decide (i.val < 32) := by
    decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ho := ones ⟨i, hi⟩
  simp only at ho
  cases wide <;> cases signed <;> by_cases h32 : i < 32 <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, UInt64.toBitVec_and, h, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, ho, hi, h32, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false]

/-- **Refinement**, for what a load leaves in its register. -/
theorem loaded_eq_spec (a : Access) (value : UInt64) :
    Core.Decode.loaded (sizeWord a.width) (if a.signExtend then 1 else 0)
      (if a.wide then 1 else 0) value = a.loaded value := by
  have ones : ∀ n : Fin 4, ∀ i : Fin 64,
      ([0xff, 0xffff, 0xffffffff, 0xffffffffffffffff][n] : UInt64).toBitVec.getLsbD i =
        decide (i.val < [8, 16, 32, 64][n]) := by decide
  have flag1 : ∀ b : Bool, ((if b then (1 : UInt64) else 0) != 0) = b := by decide
  obtain ⟨width, signed, register, wide, ordered⟩ := a
  apply UInt64.toBitVec_inj.mp
  unfold Core.Decode.loaded
  simp only [flag1]
  have masks : ∀ w : Width, Core.Decode.moved (sizeWord w) = match w with
      | .byte => 0xff | .half => 0xffff | .word => 0xffffffff
      | .double => 0xffffffffffffffff := by
    intro w; cases w <;> decide
  have signs : (0xff : UInt64) ^^^ ((0xff : UInt64) >>> 1) = 0x80 ∧
      (0xffff : UInt64) ^^^ ((0xffff : UInt64) >>> 1) = 0x8000 ∧
      (0xffffffff : UInt64) ^^^ ((0xffffffff : UInt64) >>> 1) = 0x80000000 ∧
      (0xffffffffffffffff : UInt64) ^^^ ((0xffffffffffffffff : UInt64) >>> 1) =
        0x8000000000000000 := by decide
  cases width <;> simp only [masks, signs]
  · exact used_eq value 0xff 0x80 signed wide (n := 8) (by decide)
      (fun i hi => ones 0 ⟨i, hi⟩) rfl
  · exact used_eq value 0xffff 0x8000 signed wide (n := 16) (by decide)
      (fun i hi => ones 1 ⟨i, hi⟩) rfl
  · exact used_eq value 0xffffffff 0x80000000 signed wide (n := 32) (by decide)
      (fun i hi => ones 2 ⟨i, hi⟩) rfl
  · exact used_eq value 0xffffffffffffffff 0x8000000000000000 signed wide (n := 64) (by decide)
      (fun i hi => ones 3 ⟨i, hi⟩) rfl

end Odo.Refinement.Decode
