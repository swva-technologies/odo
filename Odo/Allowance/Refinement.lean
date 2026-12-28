-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Allowance.Impl
import Odo.Allowance.Spec

/-!
# An allowance: the core meets its specification

The counts are far from the end of a word: `now + burst + cost` is below 2^64, and the
allowance is whole at most `burst` ticks from now, as `Odo.Spec.Allowance.after_le` keeps it.
-/

namespace Odo.Spec.Allowance

/-- What a guest is given is never more than there is, nor than it wants. -/
theorem grant_le (r : Rate) (now whole wanted : Nat) :
    r.grant now whole wanted ≤ wanted ∧ r.grant now whole wanted ≤ r.left now whole := by
  unfold Rate.grant; omega

/-- Units that are there cost no more ticks than are left. -/
theorem cost_le {r : Rate} {now whole granted : Nat} (h : granted ≤ r.left now whole) :
    granted * r.cost ≤ now + r.burst - max now whole :=
  Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self _ _)

/-- An allowance is never whole later than `burst` ticks from now, if it was not before. -/
theorem after_le {r : Rate} {now whole granted : Nat} (hw : whole ≤ now + r.burst)
    (hg : granted ≤ r.left now whole) : r.after now whole granted ≤ now + r.burst := by
  have := cost_le hg
  unfold Rate.after; omega

end Odo.Spec.Allowance

namespace Odo.Refinement.Allowance

open Odo.Spec.Allowance

/-- The rate that two words stand for. -/
noncomputable def rate (cost burst : UInt64) : Rate := ⟨cost.toNat, burst.toNat⟩

/-- What the core takes for how far an allowance is behind. -/
theorem behind_eq (now whole : UInt64) :
    (Core.Allowance.behind now whole).toNat = max now.toNat whole.toNat - now.toNat := by
  unfold Core.Allowance.behind
  split
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ h]
    have := UInt64.le_iff_toNat_le.mp h
    omega
  · rename_i h
    have := mt UInt64.le_iff_toNat_le.mpr h
    simp only [UInt64.toNat_zero]
    omega

/-- **Refinement**, for what a guest is given, whatever the words are. -/
theorem grant_eq_spec (now whole wanted cost burst : UInt64) :
    (Core.Allowance.grant now whole wanted cost burst).toNat =
      (rate cost burst).grant now.toNat whole.toNat wanted.toNat := by
  have hb := behind_eq now whole
  unfold Core.Allowance.grant Rate.grant Rate.left rate
  generalize Core.Allowance.behind now whole = owed at *
  have hl : (if owed ≤ burst then (burst - owed) / cost else 0 : UInt64).toNat =
      (now.toNat + burst.toNat - max now.toNat whole.toNat) / cost.toNat := by
    split
    · rename_i h
      rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ h]
      congr 1; omega
    · rename_i h
      have := mt UInt64.le_iff_toNat_le.mpr h
      rw [show now.toNat + burst.toNat - max now.toNat whole.toNat = 0 by omega, Nat.zero_div,
        UInt64.toNat_zero]
  simp only
  generalize (if owed ≤ burst then (burst - owed) / cost else 0 : UInt64) = left at *
  rw [← hl]
  split
  · rename_i h
    have := UInt64.le_iff_toNat_le.mp h
    omega
  · rename_i h
    have := mt UInt64.le_iff_toNat_le.mpr h
    omega

/-- **Refinement**, for what is left after a guest was given what `grant` says. -/
theorem after_eq_spec {now whole granted cost burst : UInt64}
    (hn : now.toNat + burst.toNat < 2 ^ 64) (hw : whole.toNat ≤ now.toNat + burst.toNat)
    (hg : granted.toNat ≤ (rate cost burst).left now.toNat whole.toNat) :
    (Core.Allowance.after now whole granted cost).toNat =
      (rate cost burst).after now.toNat whole.toNat granted.toNat := by
  have hm : granted.toNat * cost.toNat ≤ now.toNat + burst.toNat - max now.toNat whole.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ hg) (Nat.div_mul_le_self _ _)
  have hs : (if now ≤ whole then whole else now : UInt64).toNat = max now.toNat whole.toNat := by
    split
    · rename_i h
      have := UInt64.le_iff_toNat_le.mp h
      omega
    · rename_i h
      have := mt UInt64.le_iff_toNat_le.mpr h
      omega
  unfold Core.Allowance.after Rate.after rate
  rw [UInt64.toNat_add, UInt64.toNat_mul, hs]
  simp only
  rw [Nat.mod_eq_of_lt (a := granted.toNat * cost.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **Refinement**, for how long there is no unit. -/
theorem delay_eq_spec {now whole cost burst : UInt64}
    (hn : now.toNat + burst.toNat + cost.toNat < 2 ^ 64)
    (hw : whole.toNat ≤ now.toNat + burst.toNat) :
    (Core.Allowance.delay now whole cost burst).toNat =
      (rate cost burst).delay now.toNat whole.toNat := by
  have hb := behind_eq now whole
  unfold Core.Allowance.delay Rate.delay rate
  generalize Core.Allowance.behind now whole = owed at *
  have hs : (owed + cost).toNat = owed.toNat + cost.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only
  split
  · rename_i h
    have := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_zero]; omega
  · rename_i h
    have := mt UInt64.le_iff_toNat_le.mpr h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

/-- **What the Rust face does when a guest takes something**: it asks for what the guest is given
and keeps when the allowance is whole again after that.  Both are the specification's, and the
allowance is as the next call needs it. -/
theorem take_eq_spec {now whole cost burst : UInt64} (wanted : UInt64)
    (hn : now.toNat + burst.toNat < 2 ^ 64) (hw : whole.toNat ≤ now.toNat + burst.toNat) :
    let r := rate cost burst
    let granted := Core.Allowance.grant now whole wanted cost burst
    let next := Core.Allowance.after now whole granted cost
    granted.toNat = r.grant now.toNat whole.toNat wanted.toNat ∧
      next.toNat = r.after now.toNat whole.toNat (r.grant now.toNat whole.toNat wanted.toNat) ∧
      next.toNat ≤ now.toNat + burst.toNat := by
  have hg := grant_eq_spec now whole wanted cost burst
  have hl := (grant_le (rate cost burst) now.toNat whole.toNat wanted.toNat).2
  have ha := after_eq_spec (cost := cost) hn hw (by rw [hg]; exact hl)
  rw [hg] at ha
  exact ⟨hg, ha, by rw [ha]; exact after_le (r := rate cost burst) hw hl⟩

end Odo.Refinement.Allowance
