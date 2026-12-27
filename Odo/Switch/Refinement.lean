-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Switch.Impl
import Odo.Switch.Spec

/-!
# The switch between machines: the core meets its specification
-/

namespace Odo.Refinement.Switch

open Odo.Spec.Switch

/-- The lowest bit of a word. -/
private theorem low (w : UInt64) : (w &&& 1 == 1) = (w.toNat % 2 == 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem beq_toNat (a b : UInt64) : (a == b) = (a.toNat == b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toNat_inj]

/-- **Refinement**: the core delivers a frame where the specification does, if `flows` holds
what the switch permits from port `i`. -/
theorem delivers_correct {s : Switch} {flows i j own address destination source : UInt64}
    (hj : j.toNat < 64) (hf : flows.toNat.testBit j.toNat = s.flows i.toNat j.toNat)
    (hi : s.addresses[i.toNat]? = some own.toNat)
    (ha : s.addresses[j.toNat]? = some address.toNat) :
    Core.Switch.delivers flows i j own address destination source =
      if s.delivers i.toNat j.toNat destination.toNat source.toNat then 1 else 0 := by
  have hb : ((flows >>> j) &&& 1 == 1) = flows.toNat.testBit j.toNat := by
    rw [low, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hj, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    rfl
  have hl : decide (j < 64) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hj)
  have hs : (some own.toNat == some source.toNat) = (source.toNat == own.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq]; exact eq_comm
  unfold Core.Switch.delivers Switch.delivers isGroup
  simp only [hb, hl, hf, hi, ha, hs, low]
  simp only [beq_toNat, bne, Bool.and_true]

end Odo.Refinement.Switch
