-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Allowance.Theorems
import Odo.Lifecycle.Refinement

/-!
# The life of a guest: theorems
-/

namespace Odo.Spec.Lifecycle

open Odo.Spec.Allowance (Rate)

variable {restarted : Bool} {r : Rate} {s : State}

/-- Whether a guest is in the middle of a life, held or not. -/
def State.Alive (s : State) : Prop := s.phase = .running ∨ s.phase = .paused

/-- **Nothing that happens to a guest moves its count**: neither being held nor going on, whenever
it is.  So the count never goes back, and never jumps. -/
theorem count_step {now : Nat} (h : s.Fits r now) (e : Event) (h1 : s.Alive)
    (h2 : (step restarted r s now e).1.Alive) :
    (step restarted r s now e).1.count now = s.count now := by
  obtain ⟨f1, f2, -⟩ := h
  cases e <;> rcases h1 with hp | hp <;>
    simp only [step, hp, State.again, State.retry, reduceCtorEq, ite_true, ite_false] at h2 ⊢ <;>
    (repeat' split at h2) <;> simp_all [State.Alive, State.count] <;> omega

/-- **The time of a paused guest does not advance**, for as long as it is held. -/
theorem paused_count (h : s.phase = .paused) (now later : Nat) : s.count later = s.count now := by
  simp [State.count, h]

/-- The time of a guest that runs advances as the system's does. -/
theorem running_count {now : Nat} (h : s.Fits r now) (hp : s.phase = .running) (ticks : Nat) :
    s.count (now + ticks) = s.count now + ticks := by
  have := h.origin
  simp only [State.count, hp, reduceCtorEq, ite_false]; omega

/-- **A guest that begins counts from 0**, and runs. -/
theorem begun_count {now : Nat} (h : s.phase = .starting) :
    let next := (step restarted r s now .begun).1
    next.phase = .running ∧ next.count now = 0 := by
  simp [step, h, State.count]

/-- **A guest that was stopped stays so** until its manager starts it. -/
theorem stopped_stays {now : Nat} {e : Event} (h : s.phase = .stopped) (he : e ≠ .start) :
    step restarted r s now e = (s, .none) := by
  cases e <;> simp_all [step]

/-- A guest that ended by itself is not started again unless its manifest wants it to be. -/
theorem ended_stops {now : Nat} (h : s.phase = .running) (why : End) :
    (step false r s now (.ended why)).1.phase = .stopped := by
  cases why <;> simp [step, h, End.again]

/-- **A guest that waits is started again** once there is a unit for it, and not before. -/
theorem due_starts (hr : r.Valid) (h : s.phase = .waiting) (now ticks : Nat) :
    (step restarted r s (now + ticks) .due).2 = .start ↔ s.delay r now ≤ ticks := by
  rw [State.delay, ← Allowance.delay_correct hr]
  simp only [step, h, ite_true, State.retry]
  split <;> simp_all

/-- One more start, or none. -/
theorem starts_step (now : Nat) (e : Event) :
    (step restarted r s now e).1.starts =
      s.starts + if (step restarted r s now e).2 = .start then 1 else 0 := by
  cases e <;> simp only [step] <;> (repeat' split) <;>
    simp_all [State.again, State.retry] <;> (repeat' split) <;> simp_all

/-- **No two starts have one number**: over whatever happens to a guest, its number grows by one with
each start and by nothing else. -/
theorem starts_run : ∀ (events : List (Nat × Event)) (s : State),
    (run restarted r s events).1.starts =
      s.starts + (run restarted r s events).2.count .start
  | [], _ => by simp [run]
  | (now, e) :: rest, s => by
    simp only [run, starts_run rest, starts_step now e, List.count_cons, beq_iff_eq]
    omega

/-- How often a guest to which these happen is started without its manager asking for it. -/
noncomputable def ownStarts (restarted : Bool) (r : Rate) (s : State) : List (Nat × Event) → Nat
  | [] => 0
  | (now, e) :: rest =>
    (if e ≠ .start ∧ (step restarted r s now e).2 = .start then 1 else 0) +
      ownStarts restarted r (step restarted r s now e).1 rest

/-- The counts of these do not go down, from `first` on, and none is after `last`. -/
def InOrder (first last : Nat) : List (Nat × Event) → Prop
  | [] => first ≤ last
  | (now, _) :: rest => first ≤ now ∧ InOrder now last rest

/-- What an event takes from the allowance. -/
theorem whole_step (now : Nat) (e : Event) :
    let next := step restarted r s now e
    if e ≠ .start ∧ next.2 = .start then
      0 < r.left now s.whole ∧ next.1.whole = r.after now s.whole 1
    else next.1.whole = s.whole := by
  cases e <;> simp only [step] <;> (repeat' split) <;>
    simp_all [State.again, State.retry] <;> (repeat' split) <;> simp_all

/-- **The restarts of a guest that keeps ending are bounded**: the starts that its manager did not
ask for, between two counts, cost at most the ticks between them and one burst. -/
theorem restarts_bounded {last : Nat} : ∀ (events : List (Nat × Event)) (s : State) (first : Nat),
    s.whole ≤ first + r.burst → InOrder first last events →
    ownStarts restarted r s events * r.cost + max first s.whole ≤ last + r.burst
  | [], s, first, hw, ho => by
    have : first ≤ last := ho
    simp only [ownStarts]; omega
  | (now, e) :: rest, s, first, hw, ho => by
    obtain ⟨h1, h2⟩ := ho
    have hs := whole_step (restarted := restarted) (r := r) (s := s) now e
    simp only [ownStarts]
    simp only at hs
    split at hs
    · rename_i hc
      obtain ⟨hu, he⟩ := hs
      have hb := Allowance.after_le (r := r) (now := now) (whole := s.whole) (granted := 1)
        (by omega) hu
      have ih := restarts_bounded rest _ now (he ▸ hb) h2
      rw [he] at ih
      rw [ite_eq_left hc, Nat.add_mul]
      unfold Rate.after at ih
      omega
    · rename_i hc
      have ih := restarts_bounded rest _ now (by rw [hs]; omega) h2
      rw [hs] at ih
      rw [ite_eq_right hc, Nat.zero_add]
      omega

end Odo.Spec.Lifecycle
