-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Allowance.Refinement
import Odo.Lifecycle.Impl
import Odo.Lifecycle.Spec

/-!
# The life of a guest: the core meets its specification

The counts are far from the end of a word, and never go down.  `Fits` says what is so of every
state that `Odo.Spec.Lifecycle.step` brings about, and `fits_step` that it stays so.
-/

namespace Odo.Spec.Lifecycle

open Odo.Spec.Allowance (Rate)

/-- What is so of a guest's state at a count: it began before, and was paused after that, and its
allowance is whole at most a burst from now. -/
structure State.Fits (r : Rate) (s : State) (now : Nat) : Prop where
  /-- It began before. -/
  origin : s.origin ≤ now
  /-- It was paused after it began. -/
  since : s.phase = .paused → s.origin ≤ s.since ∧ s.since ≤ now
  /-- The allowance is as its own theorems need it. -/
  whole : s.whole ≤ now + r.burst

/-- It is so before the first start. -/
theorem fits_new (r : Rate) (now : Nat) : State.new.Fits r now :=
  ⟨Nat.zero_le _, (by simp [State.new]), Nat.zero_le _⟩

/-- It stays so as time passes. -/
theorem State.Fits.later {r : Rate} {s : State} {now later : Nat} (h : s.Fits r now)
    (hl : now ≤ later) : s.Fits r later :=
  ⟨Nat.le_trans h.origin hl, fun hp => ⟨(h.since hp).1, Nat.le_trans (h.since hp).2 hl⟩,
    Nat.le_trans h.whole (Nat.add_le_add_right hl _)⟩

/-- **It stays so whatever happens.** -/
theorem fits_step {restarted : Bool} {r : Rate} {s : State} {now : Nat} (h : s.Fits r now)
    (e : Event) : (step restarted r s now e).1.Fits r now := by
  obtain ⟨h1, h2, h3⟩ := h
  have retry : (s.retry r now).1.Fits r now := by
    unfold State.retry
    split
    · rename_i hu
      exact ⟨h1, (by simp [State.again]), Allowance.after_le h3 hu⟩
    · exact ⟨h1, (by simp), h3⟩
  cases e <;> simp only [step] <;> (repeat' split) <;>
    first
      | exact retry
      | exact ⟨h1, h2, h3⟩
      | exact ⟨h1, fun _ => ⟨h1, Nat.le_refl _⟩, h3⟩
      | exact ⟨h1, (by simp [State.again]), h3⟩
      | exact ⟨Nat.le_refl _, (by simp), h3⟩
      | exact ⟨h1, (by simp), h3⟩
      | (rename_i hp; have := h2 hp; exact ⟨by simp only; omega, (by simp), h3⟩)

end Odo.Spec.Lifecycle

namespace Odo.Refinement.Lifecycle

open Odo.Spec.Allowance (Rate)
open Odo.Spec.Lifecycle

/-- The word for a phase. -/
noncomputable def phaseWord : Phase → UInt64
  | .running => 0
  | .paused => 1
  | .waiting => 2
  | .starting => 3
  | .stopped => 4

/-- The word for an event. -/
noncomputable def eventWord : Event → UInt64
  | .begun => 0
  | .pause => 1
  | .resume => 2
  | .start => 3
  | .stop => 4
  | .due => 5
  | .ended .shutdown => 6
  | .ended .reset => 7
  | .ended .hung => 8
  | .ended .broken => 9

/-- The word for an action. -/
noncomputable def actionWord : Action → UInt64
  | .none => 0
  | .hold => 1
  | .go => 2
  | .halt => 3
  | .start => 4

/-- What the Rust face keeps of a guest. -/
structure Words where
  /-- The phase. -/
  phase : UInt64
  /-- The system's count when the guest's was 0. -/
  origin : UInt64
  /-- When it was paused last. -/
  since : UInt64
  /-- How often it was started. -/
  starts : UInt64
  /-- When its allowance is whole again. -/
  whole : UInt64

/-- These words hold this state. -/
def Words.Hold (w : Words) (s : State) : Prop :=
  w.phase = phaseWord s.phase ∧ w.origin.toNat = s.origin ∧ w.since.toNat = s.since ∧
    w.starts.toNat = s.starts ∧ w.whole.toNat = s.whole

/-- The calls that the Rust face makes when something happens, and what it keeps and answers
then. -/
noncomputable def step (restarted : Bool) (cost burst : UInt64) (w : Words)
    (now event : UInt64) : Words × UInt64 :=
  let flag : UInt64 := if restarted then 1 else 0
  let asks := Core.Lifecycle.asks w.phase event flag == 1
  let granted := if asks then Core.Allowance.grant now w.whole 1 cost burst else 0
  let answer := Core.Lifecycle.next w.phase event flag granted
  (⟨answer % 8, Core.Lifecycle.origin w.phase answer w.origin w.since now,
    Core.Lifecycle.since answer w.since now, Core.Lifecycle.starts answer w.starts,
    if asks then Core.Allowance.after now w.whole granted cost else w.whole⟩, answer / 8)

/-- **Refinement**: whatever happens to a guest, the face keeps what the specification does and
answers what is to be done. -/
theorem step_eq_spec {restarted : Bool} {cost burst now : UInt64} {w : Words} {s : State}
    (hw : w.Hold s) (hr : (Allowance.rate cost burst).Valid)
    (hf : s.Fits (Allowance.rate cost burst) now.toNat)
    (hn : now.toNat + burst.toNat < 2 ^ 64) (hs : s.starts + 1 < 2 ^ 64) (e : Event) :
    let spec := Spec.Lifecycle.step restarted (Allowance.rate cost burst) s now.toNat e
    let core := step restarted cost burst w now (eventWord e)
    core.1.Hold spec.1 ∧ core.2 = actionWord spec.2 := by
  obtain ⟨phase, origin, since, starts, whole⟩ := w
  obtain ⟨p, o, b, n, t⟩ := s
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  obtain ⟨f1, f2, f3⟩ := hf
  simp only at h1 h2 h3 h4 h5 f1 f2 f3 hs
  subst h1 h2 h3 h4 h5
  have ht := Allowance.take_eq_spec (cost := cost) 1 hn f3
  simp only at ht
  obtain ⟨t1, t2, -⟩ := ht
  have more : (starts + 1).toNat = starts.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hs]
  have retry : ∀ q : Phase,
      let granted := Core.Allowance.grant now whole 1 cost burst
      let s : State := ⟨q, origin.toNat, since.toNat, starts.toNat, whole.toNat⟩
      let spec := s.retry (Allowance.rate cost burst) now.toNat
      (if granted = 0 then
          spec = ({ s with phase := .waiting }, .halt) ∧
            (Core.Allowance.after now whole granted cost).toNat = whole.toNat
        else spec = ({ s.again with whole := (Core.Allowance.after now whole granted cost).toNat },
          .start)) := by
    intro q
    simp only
    unfold Rate.grant at t1 t2
    split
    · rename_i h
      rw [h] at t1
      have h0 : (Allowance.rate cost burst).left now.toNat whole.toNat = 0 := by
        simp only [UInt64.toNat_zero, UInt64.toNat_one] at t1; omega
      refine ⟨by simp [State.retry, h0], ?_⟩
      rw [t2, h0]
      obtain ⟨v1, v2⟩ := hr
      have : ¬ 0 < (Allowance.rate cost burst).left now.toNat whole.toNat := by omega
      unfold Rate.left at this
      rw [Nat.div_pos_iff] at this
      unfold Rate.after
      simp only [Nat.min_zero, Nat.zero_mul]
      omega
    · rename_i h
      have h0 : 0 < (Allowance.rate cost burst).left now.toNat whole.toNat := by
        have : (Core.Allowance.grant now whole 1 cost burst).toNat ≠ 0 :=
          fun g => h (UInt64.toNat_inj.mp g)
        omega
      rw [t2]
      simp only [State.retry, h0, ite_true, UInt64.toNat_one]
      rw [Nat.min_eq_left h0]
  have moved : p = .paused →
      (origin + (now - since)).toNat = origin.toNat + (now.toNat - since.toNat) := by
    intro hp
    obtain ⟨g1, g2⟩ := f2 hp
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g2),
      Nat.mod_eq_of_lt (by omega)]
  have retry := retry p
  simp only [step] at retry ⊢
  clear t1 t2 hr
  generalize Core.Allowance.grant now whole 1 cost burst = granted at *
  by_cases hg : granted = 0
  · rw [ite_eq_left hg] at retry
    obtain ⟨r1, r2⟩ := retry
    subst hg
    cases p <;> rcases e with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;> cases restarted <;>
      simp [Spec.Lifecycle.step, Core.Lifecycle.asks, Core.Lifecycle.next,
        Core.Lifecycle.origin, Core.Lifecycle.since, Core.Lifecycle.starts, phaseWord, eventWord,
        actionWord, Words.Hold, End.again, State.again, r1, r2, more, moved]
  · rw [ite_eq_right hg] at retry
    cases p <;> rcases e with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;> cases restarted <;>
      simp [Spec.Lifecycle.step, Core.Lifecycle.asks, Core.Lifecycle.next,
        Core.Lifecycle.origin, Core.Lifecycle.since, Core.Lifecycle.starts, phaseWord, eventWord,
        actionWord, Words.Hold, End.again, State.again, retry, hg, more, moved]

end Odo.Refinement.Lifecycle
