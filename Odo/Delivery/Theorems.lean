-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Delivery.Refinement
import Odo.Distributor.Theorems

/-!
# Interrupt delivery: theorems
-/

namespace Odo.Spec.Delivery

open Odo.Spec.Distributor

/-- Nothing is selected only when nothing may be offered: no interrupt is
forgotten. -/
theorem select_none {s : Distributor} {cpu : Nat} {held : List Held}
    (h : select s cpu held = none) {n : Nat} (hn : n < s.lines) :
    eligible s cpu held n = false := by
  have hs := selectBelow_spec s cpu held s.lines
  rw [show selectBelow s cpu held s.lines = none from h] at hs
  exact hs n hn

/-- A shared interrupt is forwarded to at most one processor. -/
theorem shared_goes_to_one {s : Distributor} {c d n : Nat} (hn : 32 ≤ n)
    (hc : forwards s c n = true) (hd : forwards s d n = true) : c = d := by
  have hb : ∀ e, s.get e n = s.irq 0 n := fun e => by
    simp only [Distributor.get, bank]; rw [ite_eq_right (by omega)]
  simp only [forwards, goesTo, hb, Bool.and_eq_true] at hc hd
  have hc := hc.2
  have hd := hd.2
  rw [ite_eq_right (by omega)] at hc hd
  split at hc
  · rename_i h1
    rw [ite_eq_left h1] at hd
    simp only [beq_iff_eq] at hc hd
    rw [hc, hd]
  · rename_i h1
    rw [ite_eq_right h1] at hd
    simp only [beq_iff_eq] at hc hd
    exact Option.some.inj (hc.symm.trans hd)

/-- A fresh offer of a selected interrupt is not stale, so a monitor that
offers and withdraws by these two rules does not go round in circles. -/
theorem offer_not_stale {s : Distributor} (wf : s.WellFormed) {cpu : Nat} {held : List Held}
    {n : Nat} (h : select s cpu held = some n) : stale s cpu (offer s cpu n) = false := by
  have hs := selectBelow_spec s cpu held s.lines
  rw [show selectBelow s cpu held s.lines = some n from h] at hs
  have hf : forwards s cpu n = true := by
    have := hs.2.1
    simp only [eligible, Bool.and_eq_true] at this
    exact this.1
  simp only [stale, offer, hf, beq_self_eq_true, Bool.true_and, Bool.not_eq_false',
    Bool.or_eq_true, Bool.not_eq_true']
  by_cases hg : isSgi n = true
  · right
    have hp : (s.get cpu n).sources ≠ 0 := by
      simp only [forwards, Irq.pending, hg, ite_true, Bool.and_eq_true, bne_iff_ne] at hf
      exact hf.1.1.2
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hp
    have hlt : k < s.processors := by
      refine Decidable.byContradiction fun hge => ?_
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (wf (bank cpu n) n).sources
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
      exact absurd hk (by simp only [Distributor.get, this]; decide)
    simp only [hg, ite_true, lowest]
    cases hfind : (List.range s.processors).find? (s.get cpu n).sources.testBit with
    | none =>
      exact absurd hk (List.find?_eq_none.mp hfind k (List.mem_range.mpr hlt))
    | some j => exact List.find?_some hfind
  · left; exact Bool.eq_false_iff.mpr hg

/-- A level-sensitive interrupt that nothing but its line holds pending is withdrawn
when the line drops before the guest has acknowledged it. -/
theorem lowered_is_withdrawn {s : Distributor} {cpu : Nat} {h : Held}
    (hp : h.progress = .pending) (hs : isSgi h.number = false) (hn : h.number < s.lines)
    (hl : (s.get cpu h.number).latch = false) (he : (s.get cpu h.number).edge = false) :
    stale (s.setLine cpu h.number false) cpu h = true := by
  have : forwards (s.setLine cpu h.number false) cpu h.number = false := by
    unfold forwards Distributor.setLine
    rw [get_modify, ite_eq_left ⟨Nat.le_refl _, Nat.lt_succ_self _, hn, rfl⟩]
    simp [Irq.pending, hs, hl, he]
  simp [stale, hp, this]

end Odo.Spec.Delivery
