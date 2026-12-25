-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Distributor

/-!
# Interrupt delivery: specification

Which interrupt a virtual processor should be offered next, and which of those
it has been offered must be taken back.

An offer lives in a list register of the processor's virtual interface, or in
the kernel's overflow set behind them, until the guest deactivates it.  `Held`
describes either.  The hardware compares an offer with the guest's priority
mask and running priority, so neither appears here.

An interrupt already held is not offered again.  One that becomes pending once
more while it is active waits for the deactivation, which is when the
architecture would signal it.
-/

namespace Odo.Spec.Delivery

open Odo.Spec.Distributor

/-- How far the guest has got with an offer. -/
inductive Progress where
  /-- Not acknowledged. -/
  | pending
  /-- Acknowledged and not deactivated. -/
  | active
  deriving DecidableEq, Repr

/-- One offer the processor holds. -/
structure Held where
  /-- The interrupt. -/
  number : Nat
  /-- For an SGI, the processor that sent it; 0 for the rest. -/
  source : Nat
  /-- The priority it was offered at. -/
  priority : Nat
  /-- How far the guest has got with it. -/
  progress : Progress
  deriving DecidableEq, Repr

/-- The lowest processor in a mask.  A shared interrupt aimed at several goes
to this one alone. -/
def lowest (processors mask : Nat) : Option Nat := (List.range processors).find? mask.testBit

/-- Whether interrupt `n` goes to processor `cpu`. -/
def goesTo (s : Distributor) (cpu n : Nat) : Bool :=
  if n < 32 then true
  else if s.processors = 1 then cpu == 0
  else lowest s.processors (s.get cpu n).targets == some cpu

/-- Whether the distributor forwards interrupt `n` to processor `cpu`. -/
def forwards (s : Distributor) (cpu n : Nat) : Bool :=
  let i := s.get cpu n
  s.enabled && i.enabled && i.pending n && !i.active && goesTo s cpu n

/-- Whether interrupt `n` may be offered: it is forwarded and not held. -/
def eligible (s : Distributor) (cpu : Nat) (held : List Held) (n : Nat) : Bool :=
  forwards s cpu n && !held.any (·.number == n)

/-- The interrupt to offer among those below `n`. -/
def selectBelow (s : Distributor) (cpu : Nat) (held : List Held) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match selectBelow s cpu held n with
    | none => if eligible s cpu held n then some n else none
    | some m =>
      if eligible s cpu held n && decide ((s.get cpu n).priority < (s.get cpu m).priority) then
        some n
      else some m

/-- The interrupt to offer next: the most urgent, and the lowest number among
equals. -/
def select (s : Distributor) (cpu : Nat) (held : List Held) : Option Nat :=
  selectBelow s cpu held s.lines

/-- The offer to make for interrupt `n`.  Several senders of one SGI are offered
one at a time, the lowest first. -/
def offer (s : Distributor) (cpu n : Nat) : Held where
  number := n
  source := if isSgi n then (lowest s.processors (s.get cpu n).sources).getD 0 else 0
  priority := (s.get cpu n).priority
  progress := .pending

/-- Whether an offer must be taken back: the guest has not acknowledged it, and
the distributor would no longer make it.  A level-sensitive interrupt whose
line has dropped is the usual case. -/
def stale (s : Distributor) (cpu : Nat) (h : Held) : Bool :=
  h.progress == .pending &&
    !(forwards s cpu h.number && (s.get cpu h.number).priority == h.priority &&
      (!isSgi h.number || (s.get cpu h.number).sources.testBit h.source))

/-- What `selectBelow` answers. -/
theorem selectBelow_spec (s : Distributor) (cpu : Nat) (held : List Held) : ∀ limit,
    match selectBelow s cpu held limit with
    | none => ∀ m < limit, eligible s cpu held m = false
    | some n => n < limit ∧ eligible s cpu held n = true ∧
        ∀ m < limit, eligible s cpu held m = true →
          (s.get cpu n).priority < (s.get cpu m).priority ∨
            ((s.get cpu n).priority = (s.get cpu m).priority ∧ n ≤ m)
  | 0 => fun m h => absurd h (Nat.not_lt_zero m)
  | limit + 1 => by
    have ih := selectBelow_spec s cpu held limit
    cases hsel : selectBelow s cpu held limit with
    | none =>
      rw [hsel] at ih
      simp only [selectBelow, hsel]
      by_cases he : eligible s cpu held limit = true
      · rw [ite_eq_left he]
        refine ⟨Nat.lt_succ_self _, he, fun m hm hme => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [ih m hlt] at hme; cases hme
        · exact .inr ⟨rfl, Nat.le_refl _⟩
      · rw [ite_eq_right he]
        intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact ih m hlt
        · exact Bool.eq_false_iff.mpr he
    | some n =>
      rw [hsel] at ih
      obtain ⟨hn, hne, hbest⟩ := ih
      simp only [selectBelow, hsel]
      by_cases hc : (eligible s cpu held limit &&
          decide ((s.get cpu limit).priority < (s.get cpu n).priority)) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨Nat.lt_succ_self _, hc.1, fun m hm hme => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rcases hbest m hlt hme with h | h <;> exact .inl (by omega)
        · exact .inr ⟨rfl, Nat.le_refl _⟩
      · rw [ite_eq_right hc]
        refine ⟨Nat.lt_succ_of_lt hn, hne, fun m hm hme => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hbest m hlt hme
        · simp only [hme, Bool.true_and, decide_eq_true_eq] at hc
          omega

/-- The selected interrupt exists, is enabled and pending, is not held, and is
the most urgent such interrupt, the lowest number among equals. -/
theorem selected_is_highest_pending_enabled {s : Distributor} {cpu : Nat} {held : List Held}
    {n : Nat} (h : select s cpu held = some n) :
    n < s.lines ∧ (s.get cpu n).enabled = true ∧ (s.get cpu n).pending n = true ∧
      (∀ x ∈ held, x.number ≠ n) ∧
      ∀ m < s.lines, eligible s cpu held m = true →
        (s.get cpu n).priority < (s.get cpu m).priority ∨
          ((s.get cpu n).priority = (s.get cpu m).priority ∧ n ≤ m) := by
  have hs := selectBelow_spec s cpu held s.lines
  rw [show selectBelow s cpu held s.lines = some n from h] at hs
  obtain ⟨hn, he, hbest⟩ := hs
  simp only [eligible, forwards, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at he
  exact ⟨hn, he.1.1.1.1.2, he.1.1.1.2, he.2, hbest⟩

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
