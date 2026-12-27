-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.Exception.Impl
import Odo.Exception.Spec
import Odo.Lanes.Refinement

/-!
# Exceptions the monitor hands to a guest: the core meets its specification
-/

namespace Odo.Spec.Exception

open Odo.Spec.Decode (field flag)

/-- The handler runs at EL1 on its own stack pointer with every interrupt and
debug exception masked, whatever the guest was doing: bits 9:0 are `0x3c5`. -/
theorem status_masked (old control : UInt64) {i : Nat} (hi : i < 10) :
    Lanes.lane 1 (status old control) i = Lanes.lane 1 0x3c5 i := by
  rw [status, Lanes.lane_pack 1 32 i _ (by omega)]
  have table : ∀ (i : Fin 10) (a b c : Bool),
      (statusBit i a b c).toNat % 2 ^ 1 = Lanes.lane 1 0x3c5 i := by decide
  exact table ⟨i, hi⟩ _ _ _

end Odo.Spec.Exception

namespace Odo.Refinement.Exception

open Odo.Spec.Decode (field flag field_lt)
open Odo.Spec.Exception
open Odo.Refinement.Decode (word_eq_iff)
open Odo.Spec.Lanes

/-- A register of single bits, as its bits. -/
theorem pack_testBit (n : Nat) (f : Nat → Bool) (i : Nat) :
    (pack 1 n fun i => (f i).toNat).testBit i = (decide (i < n) && f i) := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    have hb : (f 0).toNat % 2 = (f 0).toNat := by cases f 0 <;> rfl
    cases i with
    | zero =>
      rw [pack, Nat.testBit_zero, Nat.pow_one, hb]
      cases f 0 <;> simp
    | succ i =>
      rw [pack, Nat.testBit_succ, Nat.pow_one, hb,
        show ((f 0).toNat + 2 * pack 1 n fun i => (f (i + 1)).toNat) / 2 =
          pack 1 n fun i => (f (i + 1)).toNat by cases f 0 <;> simp <;> omega,
        ih (fun i => f (i + 1))]
      simp

/-- **Refinement**, for the status. -/
theorem status_eq_spec (old control : UInt64) :
    (Core.Exception.status old control).toNat = status old control := by
  have mask : ∀ i : Nat, ∀ m : UInt64, m.toNat = 2 ^ i →
      (control &&& m == 0) = !flag control i := by
    intro i m hm
    rw [Decode.flag_eq_testBit, Bool.eq_iff_iff, beq_iff_eq, Bool.not_eq_true', ← UInt64.toNat_inj,
      UInt64.toNat_and, hm]
    exact Decode.and_bit_eq_zero_iff control.toNat i
  apply Nat.eq_of_testBit_eq
  intro i
  rw [status, pack_testBit]
  unfold Core.Exception.status
  rw [mask 23 0x800000 rfl, mask 44 0x100000000000 rfl]
  simp only [UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and,
    ← Decode.flag_eq_testBit]
  by_cases hi : i < 64
  · have table : ∀ (i : Fin 64) (o s d : Bool),
        ((((o && (0xf1400000 : UInt64).toNat.testBit i) ||
          (if (!s) = true then (0x400000 : UInt64) else 0).toNat.testBit i) ||
          (if (!d) = true then (0 : UInt64) else 0x1000).toNat.testBit i) ||
          (0x3c5 : UInt64).toNat.testBit i) = (decide (i.val < 32) && statusBit i o s d) := by
      decide
    rw [Decode.flag_eq_testBit]
    simpa only [Decode.flag_eq_testBit] using table ⟨i, hi⟩ (old.toNat.testBit i)
      (control.toNat.testBit 23) (control.toNat.testBit 44)
  · have high : ∀ w : UInt64, w.toNat.testBit i = false := fun w =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp only [Decode.flag_eq_testBit, high, show ¬i < 32 by omega, decide_false, Bool.false_and,
      Bool.and_false, Bool.or_false]

/-- The mode both read. -/
theorem mode_eq (w : UInt64) : (w % 32).toNat = field w 0 5 := by
  simp only [UInt64.toNat_mod, field, Nat.pow_zero, Nat.div_one]; rfl

/-- **Refinement**, for the program counter. -/
theorem vector_eq_spec (st table : UInt64) :
    (Core.Exception.vector st table).toNat = vector st table := by
  have ht := table.toNat_lt
  unfold Core.Exception.vector vector Origin.ofStatus Origin.ofMode
  simp only [word_eq_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le, mode_eq, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  split
  · simp only [Origin.offset, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  split
  · simp only [Origin.offset, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  split <;>
    (simp only [Origin.offset, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)

/-- The word a reason is passed as. -/
noncomputable def reasonWord : Reason → UInt64
  | .undefined => 0
  | .abort => 1
  | .debug => 2

/-- **Refinement**, for the syndrome and whether the address goes with it. -/
theorem syndrome_eq_spec (reason : Reason) (esr st : UInt64) :
    (Core.Exception.syndrome (reasonWord reason) esr st).toNat =
      (syndrome reason esr (.ofStatus st)).value +
        if reportsAddress reason esr then 2 ^ 32 else 0 := by
  have hs : (if (st % 32 == 4 || st % 32 == 5) = true then (0x4000000 : UInt64) else 0).toNat =
      (Origin.ofStatus st).sameLevel * 2 ^ 26 := by
    unfold Origin.ofStatus Origin.ofMode
    simp only [word_eq_iff, Bool.or_eq_true, decide_eq_true_eq, mode_eq, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    generalize field st 0 5 = m
    by_cases h4 : m = 4
    · subst h4; rfl
    by_cases h5 : m = 5
    · subst h5; rfl
    simp only [h4, h5, or_self, ite_false]
    split <;> rfl
  have hl : (Origin.ofStatus st).sameLevel ≤ 1 := by
    cases Origin.ofStatus st <;> decide
  have hc : (esr / 0x4000000 % 0x40).toNat = field esr 26 6 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_div, field]; rfl
  have he := esr.toNat_lt
  unfold Core.Exception.syndrome
  simp only
  generalize (if (st % 32 == 4 || st % 32 == 5) = true then (0x4000000 : UInt64) else 0) = same
    at hs
  generalize Origin.ofStatus st = origin at hs hl ⊢
  have h6 : (esr / 0x40 % 2).toNat = field esr 6 1 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_div, field]; rfl
  have h8 : (esr / 0x100 % 2).toNat = field esr 8 1 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_div, field]; rfl
  have b6 := field_lt esr 6 1
  have b8 := field_lt esr 8 1
  have low : (esr % 0x100000000).toNat =
      field esr 26 6 * 2 ^ 26 + (flag esr 25).toNat * 2 ^ 25 + field esr 0 25 := by
    have hf : (flag esr 25).toNat = field esr 25 1 := by
      have := field_lt esr 25 1
      unfold flag
      generalize field esr 25 1 = b at this
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    rw [hf]
    simp only [UInt64.toNat_mod, field, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.div_one]
    omega
  generalize esr / 0x40 % 2 = wnr at h6
  generalize esr / 0x100 % 2 = cm at h8
  generalize esr % 0x100000000 = kept at low
  generalize esr / 0x4000000 % 0x40 = exited at hc
  have b26 := field_lt esr 26 6
  have b0 := field_lt esr 0 25
  have bl : (flag esr 25).toNat ≤ 1 := by cases flag esr 25 <;> decide
  cases reason with
  | undefined =>
    simp [reasonWord, syndrome, reportsAddress, Syndrome.value]
  | abort =>
    simp only [reasonWord, syndrome, reportsAddress, word_eq_iff, hc, decide_eq_true_eq,
      ite_true, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, ite_false,
      decide_false, decide_true, Bool.false_eq_true]
    split <;>
      simp only [Syndrome.value, externalAbort, UInt64.toNat_add, UInt64.toNat_mul, hs, h6, h8,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Bool.toNat_true] <;> omega
  | debug =>
    simp only [reasonWord, syndrome, reportsAddress, saysLevel, word_eq_iff, hc,
      decide_eq_true_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff,
      ite_false, decide_false, Bool.false_eq_true, Bool.or_eq_true, beq_iff_eq, Syndrome.value,
      UInt64.toNat_add, low]
    by_cases h34 : field esr 26 6 = 0x34
    · simp only [h34, Nat.reduceEqDiff, or_true, ite_true, hs, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    by_cases h30 : field esr 26 6 = 0x30 ∨ field esr 26 6 = 0x32
    · simp only [h34, h30, or_false, ite_true, ite_false, hs, UInt64.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
      omega
    · simp only [h34, h30, or_false, ite_false, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega

end Odo.Refinement.Exception
