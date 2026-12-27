-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Focus.Refinement

/-!
# Who hears the keyboard: theorems

`event_reaches_focus_only` says that nobody but the listener is told anything.  `believed`
follows any run of events and changes of the focus: at every moment the listener believes
what the seat keeps for it, and everyone else believes that no key is held
(`focus_change_releases`).
-/

namespace Odo.Spec.Focus

open Odo.Spec.VirtioInput (Event)

/-! ## Belief -/

/-- What a listener believes after it is told several things. -/
noncomputable def Held.hears (h : Held) (events : List Event) : Held := events.foldl Held.hear h

/-- What a listener believes of a key that the last word about it does not name. -/
private theorem hears_keys (codes : List Nat) (now h : Held) (c : Nat) :
    (h.hears (codes.map fun c => .key c (now c))) c = if c ∈ codes then now c else h c := by
  induction codes generalizing h with
  | nil => simp [Held.hears]
  | cons d codes ih =>
    have := ih (h.with d (now d))
    simp only [Held.hears, List.map_cons, List.foldl_cons, Held.hear] at this ⊢
    rw [this]
    simp only [Held.with, List.mem_cons]
    by_cases h1 : c ∈ codes
    · simp [h1]
    · by_cases h2 : c = d <;> simp [h1, h2]

/-- Nothing is believed of a code that no key has. -/
def Held.Small (h : Held) : Prop := ∀ c, codes ≤ c → h c = false

/-- After `settle` a listener believes what holds, whatever it had missed. -/
theorem settle_settles {before now : Held} (hb : before.Small) (hn : now.Small) :
    before.hears (settle before now) = now := by
  funext c
  have key : ∀ l, l = (List.range codes).filter (fun c => before c != now c) →
      (if c ∈ l then now c else before c) = now c := by
    intro l hl
    subst hl
    by_cases h : c < codes
    · by_cases e : before c = now c
      · simp [e]
      · simp [h, e]
    · simp [h, hb c (by omega), hn c (by omega)]
  unfold settle
  split
  · rename_i h; simpa [Held.hears] using key [] h.symm
  · rename_i h
    simp only [Held.hears, List.foldl_append, List.foldl_cons, List.foldl_nil, Held.hear]
    exact (hears_keys _ now before c).trans (key _ rfl)

/-- There is nothing to say to a listener that is right. -/
theorem settle_same (h : Held) : settle h h = [] := by
  have : (List.range codes).filter (fun c => h c != h c) = [] := by simp
  unfold settle; rw [this]

/-! ## One step -/

/-- An event is told to the listener that had the focus when it came, and to nobody else.  So is
what a change of the focus gives rise to. -/
theorem event_reaches_focus_only (s : Seat) (e : Event) (listener : Listener) :
    (∀ said ∈ (s.take e).2, said.to = s.focus) ∧
      ∀ said ∈ (s.turnTo listener).2, said.to = s.focus := by
  have turn : ∀ (s : Seat) (l : Listener), ∀ said ∈ (s.turnTo l).2, said.to = s.focus := by
    intro s l said h
    unfold Seat.turnTo at h
    split at h
    · cases h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  refine ⟨?_, turn s listener⟩
  intro said h
  unfold Seat.take at h
  split at h
  · split at h
    · cases h
    · simp only at h
      split at h
      · exact turn { s with down := s.down.with _ true } none said h
      · rw [List.mem_singleton.mp h]
  · simp only at h
    split at h
    · rw [List.mem_singleton.mp h]
    · cases h
  · rw [List.mem_singleton.mp h]

/-- Escape, with Control and Alt held, is told to nobody, and Odo has the focus afterwards. -/
theorem chord_reaches_nobody {s : Seat} (h : s.down chordKey = false) (hc : s.down.chord = true) :
    (s.take (.key chordKey true)).1.focus = none ∧
      ∀ said ∈ (s.take (.key chordKey true)).2, said.event ≠ .key chordKey true := by
  have keep : (s.down.with chordKey true).chord = true := by
    simpa [Held.chord, Held.with, chordKey] using hc
  have code : exists? chordKey = true := by decide
  simp only [Seat.take, code, h, keep, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
    decide_true, Bool.and_self, ite_true, Seat.turnTo]
  split
  · rename_i f; exact ⟨f.symm, fun _ h => by cases h⟩
  · refine ⟨rfl, fun said h => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    unfold settle at he
    split at he
    · cases he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
        simp [nothing]
      · rw [List.mem_singleton.mp he]; simp

/-! ## Any run -/

/-- What happens at a seat: an event, or the user's choice of who hears. -/
inductive Step where
  /-- The keyboard or the pointer says something. -/
  | event (e : Event)
  /-- The focus goes to a listener. -/
  | turn (listener : Listener)

/-- A step. -/
noncomputable def Seat.step (s : Seat) : Step → Seat × List Said
  | .event e => s.take e
  | .turn listener => s.turnTo listener

/-- Several steps, with all that is said. -/
noncomputable def Seat.run (s : Seat) : List Step → Seat × List Said
  | [] => (s, [])
  | step :: steps => ((s.step step).1.run steps |>.1, (s.step step).2 ++ ((s.step step).1.run steps).2)

/-- What is said to one listener. -/
noncomputable def saidTo (listener : Listener) (said : List Said) : List Event :=
  (said.filter (·.to = listener)).map (·.event)

/-- What a listener must believe: what the seat told it if it has the focus, and otherwise that
no key is held. -/
noncomputable def Seat.belief (s : Seat) (listener : Listener) : Held :=
  if listener = s.focus then s.told else nothing

/-- What holds of a seat at any moment. -/
structure Seat.Kept (s : Seat) : Prop where
  /-- The listener was told only of keys that are held. -/
  true' : ∀ c, s.told c = true → s.down c = true
  /-- Only a key is held. -/
  small : s.down.Small

private theorem Seat.Kept.told_small {s : Seat} (k : s.Kept) : s.told.Small := fun c hc => by
  cases h : s.told c
  · rfl
  · have := k.true' c h; rw [k.small c hc] at this; cases this

/-- A seat begins well. -/
theorem kept_new : Seat.new.Kept := ⟨fun _ h => h, fun _ _ => rfl⟩

private theorem small_nothing : nothing.Small := fun _ _ => rfl

private theorem saidTo_map (focus listener : Listener) (events : List Event) :
    saidTo listener (events.map (⟨focus, ·⟩)) = if listener = focus then events else [] := by
  unfold saidTo
  by_cases h : listener = focus
  · subst h
    simp [List.filter_map, Function.comp_def]
  · simp [h, List.filter_map, Function.comp_def, Ne.symm h]

/-- What a change of the focus says is what makes everyone believe right. -/
private theorem turn_belief {s : Seat} (k : s.Kept) (listener other : Listener) :
    (s.belief other).hears (saidTo other (s.turnTo listener).2) =
      (s.turnTo listener).1.belief other := by
  unfold Seat.turnTo
  split
  · rfl
  · rw [saidTo_map]
    unfold Seat.belief
    by_cases h : other = s.focus
    · simp only [h, ite_true, settle_settles k.told_small small_nothing]; split <;> rfl
    · simp only [h, ite_false]; split <;> rfl

/-- One key that is said. -/
private theorem said_belief (s : Seat) (code : Nat) (down : Bool) (held : Held) (other : Listener) :
    (s.belief other).hears (saidTo other [⟨s.focus, .key code down⟩]) =
      Seat.belief { s with down := held, told := s.told.with code down } other := by
  have := saidTo_map s.focus other [.key code down]
  rw [List.map_singleton] at this
  rw [this]
  unfold Seat.belief
  split <;> rfl

/-- After a step everyone believes right, if they did before. -/
theorem step_belief {s : Seat} (k : s.Kept) (step : Step) (listener : Listener) :
    (s.belief listener).hears (saidTo listener (s.step step).2) = (s.step step).1.belief listener := by
  cases step with
  | turn other => exact turn_belief k other listener
  | event e =>
    simp only [Seat.step]
    unfold Seat.take
    split
    · rename_i code
      split
      · rfl
      · rename_i hc
        simp only
        split
        · refine turn_belief (s := { s with down := s.down.with code true }) ⟨fun c h => ?_, fun c h => ?_⟩
            none listener
          · simp only [Held.with]; split
            · rfl
            · exact k.true' c h
          · simp only [Held.with]; split
            · rename_i e
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, exists?,
                VirtioInput.isKey, VirtioInput.isButton, decide_eq_true_eq] at hc
              unfold codes at h; omega
            · exact k.small c h
        · exact said_belief s code true _ listener
    · rename_i code
      simp only
      split
      · exact said_belief s code false _ listener
      · rfl
    · rename_i h1 h2
      have := saidTo_map s.focus listener [e]
      rw [List.map_singleton] at this
      simp only [this]
      unfold Seat.belief
      cases e with
      | key code down =>
        cases down
        · exact absurd rfl (h2 code)
        · exact absurd rfl (h1 code)
      | _ => split <;> rfl

/-- And the seat still keeps what is true. -/
theorem Seat.Kept.step {s : Seat} (k : s.Kept) (step : Step) : (s.step step).1.Kept := by
  have turn : ∀ {s : Seat} (_ : s.Kept) (l : Listener), (s.turnTo l).1.Kept := by
    intro s k l
    unfold Seat.turnTo
    split
    · exact k
    · exact ⟨fun _ h => by simp [nothing] at h, k.small⟩
  cases step with
  | turn listener => exact turn k listener
  | event e =>
    simp only [Seat.step]
    unfold Seat.take
    split
    · rename_i code
      split
      · exact k
      · rename_i hc
        have small : (s.down.with code true).Small := fun c h => by
          simp only [Held.with]; split
          · rename_i e
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, exists?,
              VirtioInput.isKey, VirtioInput.isButton, decide_eq_true_eq] at hc
            unfold codes at h; omega
          · exact k.small c h
        have still : ∀ c, s.told c = true → (s.down.with code true) c = true := fun c h => by
          simp only [Held.with]; split
          · rfl
          · exact k.true' c h
        simp only
        split
        · exact turn (s := { s with down := s.down.with code true }) ⟨still, small⟩ none
        · refine ⟨fun c h => ?_, small⟩
          simp only [Held.with] at h ⊢
          split
          · rfl
          · rename_i e; rw [ite_eq_right e] at h; exact k.true' c h
    · rename_i code
      have small : (s.down.with code false).Small := fun c h => by
        simp only [Held.with]; split
        · rfl
        · exact k.small c h
      simp only
      split
      · refine ⟨fun c h => ?_, small⟩
        simp only [Held.with] at h ⊢
        split
        · rename_i e; rw [ite_eq_left e] at h; cases h
        · rename_i e; rw [ite_eq_right e] at h; exact k.true' c h
      · rename_i hn
        refine ⟨fun c h => ?_, small⟩
        simp only [Held.with]
        split
        · rename_i e; subst e; exact absurd h hn
        · exact k.true' c h
    · exact k

/-- After any run, every listener believes what the seat keeps for it. -/
theorem believed {s : Seat} (k : s.Kept) (steps : List Step) (listener : Listener) :
    (s.belief listener).hears (saidTo listener (s.run steps).2) =
      (s.run steps).1.belief listener := by
  induction steps generalizing s with
  | nil => rfl
  | cons step steps ih =>
    simp only [Seat.run]
    rw [← ih (k.step step), ← step_belief k step listener]
    simp only [saidTo, List.filter_append, List.map_append, Held.hears, List.foldl_append]

/-- Whoever does not have the focus believes that no key is held, after any run from the start.
So a key that is held while the focus changes is not held for the one that lost it, nor for the
one that gains it. -/
theorem focus_change_releases (steps : List Step) (listener : Listener)
    (h : (Seat.new.run steps).1.focus ≠ listener) :
    nothing.hears (saidTo listener (Seat.new.run steps).2) = nothing := by
  have := believed kept_new steps listener
  have start : Seat.new.belief listener = nothing := by unfold Seat.belief; split <;> rfl
  rw [start] at this
  rw [this]; unfold Seat.belief; rw [ite_eq_right (Ne.symm h)]

/-- Once every key is up, nobody believes that one is held. -/
theorem all_up {s : Seat} (k : s.Kept) (h : s.down = nothing) (listener : Listener) :
    s.belief listener = nothing := by
  unfold Seat.belief
  split
  · funext c
    cases e : s.told c
    · rfl
    · have := k.true' c e; rw [h] at this; exact this.symm
  · rfl

end Odo.Spec.Focus
