-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Clock.Impl
import Odo.Clock.Spec
import Odo.Decode.Refinement

/-!
# A real-time clock: the core meets its specification
-/

namespace Odo.Refinement.Clock

open Odo.Refinement.Decode (word_eq_iff)

/-- The low 32 bits of a word. -/
theorem low (w : UInt64) : (w &&& 0xffffffff).toNat = w.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- The core's table of identification bytes is the specification's. -/
theorem identity_table : ∀ i : Fin 32,
    (if (UInt64.ofNat (0xfe0 + i)) &&& 3 == 0 then
      ((0xb105f00d00041031 : UInt64) >>> ((UInt64.ofNat (0xfe0 + i) - 0xfe0) * 2)) &&& 0xff
      else 0).toNat =
      if (0xfe0 + i.val) % 4 = 0 then Spec.Clock.identity.getD (i.val / 4) 0 else 0 := by
  decide

/-- **Refinement**, for a read, at every offset. -/
theorem read_eq_spec (offset now ahead : UInt64) :
    (Core.Clock.read offset now ahead).toNat =
      Spec.Clock.read offset.toNat now.toNat ahead.toNat := by
  unfold Core.Clock.read Spec.Clock.read Spec.Clock.time Spec.Clock.control
    Spec.Clock.identification Spec.Clock.guestTime
  simp only [word_eq_iff offset 0, word_eq_iff offset 0xc, decide_eq_true_eq, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  by_cases h : offset.toNat = 0
  · rw [ite_eq_left (by simpa using h), ite_eq_left h, low, UInt64.toNat_add]; omega
  rw [ite_eq_right (by simpa using h), ite_eq_right h]
  by_cases h : offset.toNat = 0xc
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
      have hl : Spec.Clock.identity.length ≤ (offset.toNat - 0xfe0) / 4 :=
        show 8 ≤ _ by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, Option.getD_none, UInt64.toNat_zero]
    · exact UInt64.toNat_zero

/-- **Refinement**, for a write, at every offset and value. -/
theorem write_eq_spec (offset value now ahead : UInt64) :
    (Core.Clock.write offset value now ahead).toNat =
      Spec.Clock.write offset.toNat value.toNat now.toNat ahead.toNat := by
  unfold Core.Clock.write Spec.Clock.write Spec.Clock.load
  simp only [word_eq_iff offset 8, decide_eq_true_eq, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  split
  · have := value.toNat_lt
    have := now.toNat_lt
    rw [low, UInt64.toNat_sub]; omega
  · rfl

end Odo.Refinement.Clock
