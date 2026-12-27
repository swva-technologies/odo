-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Console.Impl
import Odo.Console.Spec
import Odo.Decode.Refinement

/-!
# A development console: the core meets its specification
-/

namespace Odo.Refinement.Console

open Odo.Refinement.Decode (word_eq_iff)

/-- Reads the word the core answers a write with. -/
noncomputable def sent (w : UInt64) : Option Nat := if w = 0 then none else some (w.toNat - 256)

/-- The core's table of identification bytes is the specification's. -/
theorem identity_table : ∀ i : Fin 32,
    (if (UInt64.ofNat (0xfe0 + i)) &&& 3 == 0 then
      ((0xb105f00d00141011 : UInt64) >>> ((UInt64.ofNat (0xfe0 + i) - 0xfe0) * 2)) &&& 0xff
      else 0).toNat =
      if (0xfe0 + i.val) % 4 = 0 then Spec.Console.identity.getD (i.val / 4) 0 else 0 := by
  decide

/-- **Refinement**, for a read, at every offset. -/
theorem read_eq_spec (offset : UInt64) :
    (Core.Console.read offset).toNat = Spec.Console.read offset.toNat := by
  unfold Core.Console.read Spec.Console.read Spec.Console.flags Spec.Console.identification
  simp only [word_eq_iff offset 0x18, decide_eq_true_eq, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  by_cases h : offset.toNat = 0x18
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  rw [ite_eq_right h, ite_eq_right h]
  by_cases hr : 0xfe0 ≤ offset.toNat ∧ offset.toNat < 0x1000
  · have ht := identity_table ⟨offset.toNat - 0xfe0, by omega⟩
    simp only [show 0xfe0 + (offset.toNat - 0xfe0) = offset.toNat by omega,
      UInt64.ofNat_toNat] at ht
    have h1 : (0xfe0 : UInt64) ≤ offset := UInt64.le_iff_toNat_le.mpr hr.1
    have h2 : offset < 0x1000 := UInt64.lt_iff_toNat_lt.mpr hr.2
    simp only [h1, h2, decide_true, Bool.true_and, hr.1, true_and]
    exact ht
  · have : ¬(decide ((0xfe0 : UInt64) ≤ offset) && decide (offset < 0x1000) &&
        offset &&& 3 == 0) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt]
      exact fun h => hr h.1
    rw [ite_eq_right this]
    split
    · rename_i hs
      have hl : Spec.Console.identity.length ≤ (offset.toNat - 0xfe0) / 4 :=
        show 8 ≤ _ by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, Option.getD_none, UInt64.toNat_zero]
    · exact UInt64.toNat_zero

/-- **Refinement**, for a write, at every offset and value. -/
theorem write_eq_spec (offset value : UInt64) :
    sent (Core.Console.write offset value) =
      Spec.Console.write offset.toNat value.toNat := by
  unfold Core.Console.write Spec.Console.write Spec.Console.data
  simp only [word_eq_iff offset 0, decide_eq_true_eq]
  by_cases h : offset.toNat = 0
  · have hv : (0x100 ||| (value &&& 0xff) : UInt64).toNat = 256 + value.toNat % 256 := by
      rw [UInt64.toNat_or, UInt64.toNat_and]
      have : value.toNat &&& (0xff : UInt64).toNat = value.toNat % 2 ^ 8 :=
        Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [this]
      exact (Nat.two_pow_add_eq_or_of_lt (i := 8) (Nat.mod_lt _ (by decide)) 1).symm
    rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h), sent, ite_eq_right, hv,
      Nat.add_sub_cancel_left]
    intro hz
    rw [hz, UInt64.toNat_zero] at hv
    omega
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]; rfl

end Odo.Refinement.Console
