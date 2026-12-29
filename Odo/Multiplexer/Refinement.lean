-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Multiplexer.Impl
import Odo.Multiplexer.Spec

/-!
# One terminal for many machines: the core meets its specification
-/

namespace Odo.Refinement.Multiplexer

open Odo.Spec.Multiplexer

/-- The number of a place in an escape sequence. -/
noncomputable def escapeWord : Escape → UInt64
  | .plain => 0
  | .begun => 1
  | .order => 2
  | .text => 3

/-- The words for what is shown of a byte. -/
noncomputable def shownWord : Shown → UInt64
  | .nothing => 0
  | .character c => (0x100 : UInt64) ||| (c.toUInt64 <<< 16)
  | .ending => 0x200

/-- **Refinement**, for a byte that a stream writes. -/
theorem clean_correct (e : Escape) (b : UInt8) :
    Core.Multiplexer.clean (escapeWord e) b.toUInt64 =
      escapeWord (clean e b).1 ||| shownWord (clean e b).2 := by
  revert b
  cases e <;> decide +kernel

/-- The number of a place for rows. -/
noncomputable def placeWord : Place → UInt64
  | .whole => 0
  | .bottom => 1
  | .above => 2
  | .nowhere => 3

/-- **Refinement**, for where a stream's rows go. -/
theorem place_correct (focus stream : UInt64) :
    Core.Multiplexer.place focus stream = placeWord (place focus.toNat stream.toNat) := by
  have h (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, decide_eq_true_eq]
  unfold Core.Multiplexer.place place
  simp only [h, UInt64.toNat_zero, decide_eq_true_eq]
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- The words for who hears a byte. -/
noncomputable def hearWord : Nat × Option Nat → Nat
  | (focus, to) => focus + 256 * to.getD 0

/-- **Refinement**, for a byte that is typed. -/
theorem hear_correct (focus machines : UInt64) (b : UInt8) (hf : focus.toNat < streams) :
    (Core.Multiplexer.hear focus machines b.toUInt64).toNat =
      hearWord (hear focus.toNat machines.toNat b) := by
  have h (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, decide_eq_true_eq]
  have hb : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have hb' : b.toNat < 256 := b.toNat_lt
  unfold streams at hf
  unfold Core.Multiplexer.hear hear back
  simp only [h, hb, UInt64.toNat_zero, decide_eq_true_eq, UInt64.reduceToNat, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, Bool.and_eq_true, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.reduceToNat]
  by_cases h0 : focus.toNat = 0
  · simp only [h0, ite_true]
    by_cases h1 : 49 ≤ b.toNat
    · have sub (n : UInt64) (hn : n.toNat ≤ b.toNat) :
          (b.toUInt64 - n).toNat = b.toNat - n.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hb]
      rw [sub 49 h1]
      have : (49 : UInt64).toNat = 49 := rfl
      split <;> split
      · rw [sub 48 (Nat.le_of_succ_le h1)]; rfl
      · omega
      · omega
      · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · simp only [h0, ite_false]
    split
    · rfl
    · simp only [hearWord, Option.getD_some]
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
      have : focus.toNat <<< ((8 : UInt64).toNat % 64) % 2 ^ 64 = 2 ^ 8 * focus.toNat := by
        rw [show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]; omega
      rw [this, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
      omega

end Odo.Refinement.Multiplexer
