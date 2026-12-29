-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Multiplexer.Refinement

/-!
# One terminal for many machines: theorems

`typed_reaches_chosen_only`, `back_reaches_nobody` and `heard_whatever_is_written` are about the
keyboard: a machine hears what is typed while it is chosen and nothing else, and no machine can
change who is chosen.  `sent_rows` and `sent_safe` are about what the terminal is sent, after any
run: rows that each say whose they are, and no byte that gives a terminal an order.
-/

namespace Odo.Spec.Multiplexer

/-! ## Who hears -/

/-- What a stream writes changes nothing about who hears. -/
theorem write_keeps_focus (s : Screen) (stream : Nat) (b : UInt8) :
    (s.write stream b).1.focus = s.focus := by
  unfold Screen.write
  simp only
  split
  · rfl
  · rfl
  · split <;> rfl

private theorem turnTo_focus (s : Screen) (stream : Nat) : (s.turnTo stream).1.focus = stream := by
  unfold Screen.turnTo
  split
  · rename_i h; exact h.symm
  · rfl

/-- A byte that is typed is heard by the chosen machine or by none. -/
theorem typed_reaches_chosen_only {s : Screen} {machines stream : Nat} {b : UInt8}
    (h : (s.type machines b).2.1 = some stream) : stream = s.focus ∧ stream ≠ 0 ∧ b ≠ back := by
  simp only [Screen.type, hear] at h
  split at h
  · split at h <;> cases h
  · rename_i h0
    split at h
    · cases h
    · rename_i hb
      cases h
      exact ⟨rfl, h0, hb⟩

/-- Control and `]` are heard by no machine, and Odo hears afterwards. -/
theorem back_reaches_nobody (s : Screen) (machines : Nat) :
    (s.type machines back).2.1 = none ∧ (s.type machines back).1.focus = 0 := by
  simp only [Screen.type, turnTo_focus, hear]
  split
  · have : ¬(49 ≤ back.toNat ∧ back.toNat < 49 + machines ∧ back ≤ 57) := fun h =>
      absurd h.1 (by decide)
    rw [ite_eq_right this]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Only a machine that there is, or Odo, is ever chosen. -/
theorem hear_small {focus machines : Nat} (hf : focus < streams) (hm : focus ≤ machines) (b : UInt8) :
    (hear focus machines b).1 < streams ∧ (hear focus machines b).1 ≤ machines := by
  unfold streams at *
  unfold hear
  split
  · split
    · rename_i h
      have := UInt8.le_iff_toNat_le.mp h.2.2
      have e : (57 : UInt8).toNat = 57 := rfl
      simp only
      omega
    · exact ⟨by decide, Nat.zero_le _⟩
  · split
    · exact ⟨by decide, Nat.zero_le _⟩
    · exact ⟨hf, hm⟩

/-! ## Any run -/

/-- What happens at a terminal. -/
inductive Step where
  /-- A stream writes a byte. -/
  | write (stream : Nat) (b : UInt8)
  /-- Somebody types one. -/
  | type (b : UInt8)

/-- Several steps: the screen afterwards, who heard which bytes, and what the terminal was sent. -/
noncomputable def Screen.run (s : Screen) (machines : Nat) :
    List Step → Screen × List (Nat × UInt8) × List UInt8
  | [] => (s, [], [])
  | .write stream b :: steps =>
    let (s, sent) := s.write stream b
    let (s, heard, more) := s.run machines steps
    (s, heard, sent ++ more)
  | .type b :: steps =>
    let (s, to, sent) := s.type machines b
    let (s, heard, more) := s.run machines steps
    (s, (to.map (·, b)).toList ++ heard, sent ++ more)

/-- Whether a step is somebody typing. -/
noncomputable def Step.isTyped : Step → Bool
  | .type _ => true
  | .write _ _ => false

/-- **Who hears what depends on what is typed alone.**  Whatever the machines write, and whenever, each hears the
same. -/
theorem heard_whatever_is_written (machines : Nat) (steps : List Step) (s t : Screen)
    (h : s.focus = t.focus) :
    (s.run machines steps).2.1 = (t.run machines (steps.filter (·.isTyped))).2.1 := by
  induction steps generalizing s t with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | write stream b =>
      rw [List.filter_cons_of_neg (by simp [Step.isTyped])]
      exact ih _ _ ((write_keeps_focus s stream b).trans h)
    | type b =>
      rw [List.filter_cons_of_pos rfl]
      simp only [Screen.run]
      have e : (s.type machines b).1.focus = (t.type machines b).1.focus := by
        simp only [Screen.type, turnTo_focus, h]
      have to : (s.type machines b).2.1 = (t.type machines b).2.1 := by simp only [Screen.type, h]
      rw [ih _ _ e, to]

/-! ## What the terminal is sent -/

/-- A printable character of ASCII. -/
def Printable (b : UInt8) : Prop := 32 ≤ b.toNat ∧ b.toNat ≤ 126

/-- What a stream's bytes show, with 10 for the end of a row. -/
noncomputable def shownOf (e : Escape) : List UInt8 → List UInt8
  | [] => []
  | b :: bytes =>
    (match (clean e b).2 with
      | .nothing => []
      | .character c => [c]
      | .ending => [10]) ++ shownOf (clean e b).1 bytes

/-- What a stream wrote in some steps. -/
noncomputable def wrote (stream : Nat) (steps : List Step) : List UInt8 :=
  steps.filterMap fun
    | .write s b => if s = stream then some b else none
    | .type _ => none

/-- A row of the terminal. -/
structure Line where
  /-- Whose it is. -/
  stream : Nat
  /-- It goes on from the one before. -/
  goesOn : Bool
  /-- What it says. -/
  text : List UInt8

/-- What the terminal is sent for a row. -/
noncomputable def Line.bytes (l : Line) : List UInt8 := mark l.stream l.goesOn ++ l.text ++ ending

/-- What a row says was said by the one that it names, in one piece and in one row, and it fits. -/
structure Line.Right (said : Nat → List UInt8) (l : Line) : Prop where
  /-- It names a stream. -/
  stream : l.stream < streams
  /-- It fits. -/
  short : l.text.length ≤ width
  /-- It is part of what that stream said. -/
  own : l.text <:+: said l.stream
  /-- A terminal takes it for text. -/
  plain : ∀ c ∈ l.text, Printable c

/-- What holds of a screen at any moment, if each stream said this and the terminal was sent this. -/
structure Kept (s : Screen) (said : Nat → List UInt8) (sent : List UInt8) : Prop where
  /-- Who hears is a stream. -/
  focus : s.focus < streams
  /-- Rows fit. -/
  short : ∀ w, (s.rows w).text.length ≤ width
  /-- A row is what its stream said last. -/
  own : ∀ w, (s.rows w).text <:+ said w
  /-- A terminal takes it for text. -/
  plain : ∀ w, ∀ c ∈ (s.rows w).text, Printable c
  /-- The terminal was sent whole rows, and the one at the bottom. -/
  lines : ∃ lines : List Line, sent = lines.flatMap (·.bytes) ++ s.last ∧ ∀ l ∈ lines, l.Right said

private theorem clean_printable {e : Escape} {b c : UInt8} (h : (clean e b).2 = .character c) :
    Printable c := by
  have key : ∀ b : UInt8, (match (clean e b).2 with
      | .character c => decide (32 ≤ c.toNat ∧ c.toNat ≤ 126)
      | _ => true) = true := by cases e <;> decide +kernel
  have := key b
  rw [h] at this
  simpa [Printable] using this

private theorem Kept.row {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    {w : Nat} (hw : w < streams) : Line.Right said ⟨w, (s.rows w).goesOn, (s.rows w).text⟩ :=
  ⟨hw, k.short w, (k.own w).isInfix, k.plain w⟩

private theorem change_same {α : Type} (f : Nat → α) (w : Nat) (v : α) : change f w v w = v := by
  simp [change]

private theorem change_other {α : Type} (f : Nat → α) {w x : Nat} (v : α) (h : x ≠ w) :
    change f w v x = f x := by simp [change, h]

private theorem close_last {s : Screen} (hf : s.focus < streams) {said : Nat → List UInt8}
    {sent : List UInt8} (k : Kept s said sent) :
    ∃ lines : List Line, s.last ++ s.close = lines.flatMap (·.bytes) ∧ ∀ l ∈ lines, l.Right said := by
  unfold Screen.close
  by_cases h : s.last = []
  · exact ⟨[], by simp [h], fun _ h => by cases h⟩
  · refine ⟨[⟨s.focus, (s.rows s.focus).goesOn, (s.rows s.focus).text⟩], ?_, fun l hl => ?_⟩
    · rw [ite_eq_right h]
      unfold Screen.last begun at *
      split at h
      · exact absurd rfl h
      · split at h
        · exact absurd rfl h
        · rename_i h0 h1
          simp [Line.bytes, h0, h1]
    · rw [List.mem_singleton.mp hl]; exact k.row hf

/-- A row that ends. -/
private theorem Kept.finish {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    {w : Nat} (hw : w < streams) (full : Bool) :
    Kept (s.finish w full).1 said (sent ++ (s.finish w full).2) := by
  have rows : ∀ x, ((s.finish w full).1.rows x).text = [] ∨ (s.finish w full).1.rows x = s.rows x := by
    intro x
    by_cases h : x = w
    · subst h; exact .inl (by simp [Screen.finish, change])
    · exact .inr (change_other _ _ h)
  refine ⟨k.focus, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rcases rows x with h | h <;> rw [h]
    · exact Nat.zero_le _
    · exact k.short x
  · rcases rows x with h | h <;> rw [h]
    · exact List.nil_suffix
    · exact k.own x
  · rcases rows x with h | h <;> rw [h]
    · intro _ h; cases h
    · exact k.plain x
  obtain ⟨lines, hs, hl⟩ := k.lines
  let line : Line := ⟨w, (s.rows w).goesOn, (s.rows w).text⟩
  have right : line.Right said := k.row hw
  have more : ∀ l ∈ lines ++ [line], l.Right said := fun l h => by
    rcases List.mem_append.mp h with h | h
    · exact hl l h
    · rw [List.mem_singleton.mp h]; exact right
  have whole : line.bytes = mark w (s.rows w).goesOn ++ (s.rows w).text ++ ending := rfl
  unfold Screen.finish
  simp only
  unfold place
  by_cases h0 : s.focus = 0
  · refine ⟨lines ++ [line], ?_, more⟩
    simp [h0, hs, Screen.last, whole]
  simp only [h0, ite_false]
  by_cases h1 : w = s.focus
  · subst h1
    refine ⟨lines ++ [line], ?_, more⟩
    have e : Screen.last { s with rows := change s.rows s.focus ⟨[], full⟩ } = [] := by
      simp [Screen.last, begun, change]
    rw [e]
    simp only [ite_true, List.flatMap_append, List.flatMap_singleton, whole, hs, List.append_nil]
    by_cases h2 : (s.rows s.focus).text = []
    · simp [h2, Screen.last, begun]
    · simp [h2, Screen.last, begun, h0]
  simp only [h1, ite_false]
  have e : Screen.last { s with rows := change s.rows w ⟨[], full⟩ } = s.last := by
    simp only [Screen.last, change_other _ _ (Ne.symm h1)]
  rw [e]
  by_cases h2 : w = 0
  · simp only [h2, ite_true]
    obtain ⟨closed, hc, hr⟩ := close_last k.focus k
    refine ⟨lines ++ closed ++ [line], ?_, fun l h => ?_⟩
    · rw [List.flatMap_append, List.flatMap_append, ← hc, List.flatMap_singleton, whole, hs, h2]
      simp only [List.append_assoc]
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact hl l h
        · exact hr l h
      · rw [List.mem_singleton.mp h]; exact right
  · simp only [h2, ite_false, List.append_nil]
    exact ⟨lines, hs, hl⟩

/-- A stream says more, and its row is empty or has it. -/
private theorem Kept.says {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    (w : Nat) (more : List UInt8) (h : (s.rows w).text = []) :
    Kept s (change said w (said w ++ more)) sent := by
  refine ⟨k.focus, k.short, fun x => ?_, k.plain, ?_⟩
  · by_cases e : x = w
    · subst e; rw [h]; exact List.nil_suffix
    · rw [change_other _ _ e]; exact k.own x
  · obtain ⟨lines, hs, hl⟩ := k.lines
    refine ⟨lines, hs, fun l h => ⟨(hl l h).stream, (hl l h).short, ?_, (hl l h).plain⟩⟩
    by_cases e : l.stream = w
    · rw [e, change_same, ← e]
      exact (hl l h).own.trans (List.prefix_append _ _).isInfix
    · rw [change_other _ _ e]; exact (hl l h).own

/-- A character more. -/
private theorem Kept.add {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    {w : Nat} {c : UInt8} (hc : Printable c) (room : (s.rows w).text.length < width) :
    Kept (s.add w c).1 (change said w (said w ++ [c])) (sent ++ (s.add w c).2) := by
  have rows : ∀ x, ((s.add w c).1.rows x).text = if x = w then (s.rows w).text ++ [c] else (s.rows x).text := by
    intro x
    simp only [Screen.add, change]
    split <;> rfl
  refine ⟨k.focus, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [rows]; split
    · rw [List.length_append]; exact room
    · exact k.short x
  · rw [rows]; split
    · rename_i e; subst e; rw [change_same]
      obtain ⟨t, ht⟩ := k.own x
      exact ⟨t, by rw [← List.append_assoc, ht]⟩
    · rename_i e; rw [change_other _ _ e]; exact k.own x
  · rw [rows]; split
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact k.plain w d hd
      · rw [List.mem_singleton.mp hd]; exact hc
    · exact k.plain x
  · obtain ⟨lines, hs, hl⟩ := k.lines
    refine ⟨lines, ?_, fun l h => ⟨(hl l h).stream, (hl l h).short, ?_, (hl l h).plain⟩⟩
    · rw [hs, List.append_assoc]
      congr 1
      unfold Screen.add place
      by_cases h0 : s.focus = 0
      · simp [Screen.last, h0]
      by_cases h1 : w = s.focus
      · subst h1
        by_cases h2 : (s.rows s.focus).text = [] <;> simp [Screen.last, begun, h0, h2, change]
      · by_cases h2 : w = 0 <;> simp [Screen.last, h0, h1, h2, change_other _ _ (Ne.symm h1)] <;>
          simp [change, Ne.symm h0, h0]
    · by_cases e : l.stream = w
      · rw [e, change_same, ← e]
        exact (hl l h).own.trans (List.prefix_append _ _).isInfix
      · rw [change_other _ _ e]; exact (hl l h).own

private theorem Kept.escape {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    (escapes : Nat → Escape) : Kept { s with escapes } said sent :=
  ⟨k.focus, k.short, k.own, k.plain, k.lines⟩

/-- What a stream says with one byte. -/
noncomputable def shows (e : Escape) (b : UInt8) : List UInt8 := shownOf e [b]

private theorem change_id {α : Type} (f : Nat → α) (w : Nat) : change f w (f w) = f := by
  funext x; simp only [change]; split
  · rename_i h; rw [h]
  · rfl

/-- A byte that a stream writes. -/
private theorem Kept.write {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    {w : Nat} (hw : w < streams) (b : UInt8) :
    Kept (s.write w b).1 (change said w (said w ++ shows (s.escapes w) b)) (sent ++ (s.write w b).2) := by
  have k' := k.escape (change s.escapes w (clean (s.escapes w) b).1)
  unfold Screen.write shows shownOf shownOf
  simp only
  cases h : (clean (s.escapes w) b).2 with
  | nothing => simp only [List.append_nil, change_id]; exact k'
  | ending =>
    simp only [List.append_nil]
    exact (k'.finish hw false).says w [10] (by simp [Screen.finish, change])
  | character c =>
    have hc := clean_printable h
    simp only [List.append_nil]
    split
    · rename_i room; exact k'.add hc room
    · simp only [← List.append_assoc]
      exact (k'.finish hw true).add hc (by simp [Screen.finish, change, width])

/-- A byte that is typed. -/
private theorem Kept.type {s : Screen} {said : Nat → List UInt8} {sent : List UInt8} (k : Kept s said sent)
    {machines : Nat} (hm : s.focus ≤ machines) (b : UInt8) :
    Kept (s.type machines b).1 said (sent ++ (s.type machines b).2.2) := by
  have small := (hear_small k.focus hm b).1
  simp only [Screen.type]
  generalize (hear s.focus machines b).1 = next at small
  unfold Screen.turnTo
  split
  · rw [List.append_nil]; exact k
  · refine ⟨small, k.short, k.own, k.plain, ?_⟩
    obtain ⟨lines, hs, hl⟩ := k.lines
    obtain ⟨closed, hc, hr⟩ := close_last k.focus k
    refine ⟨lines ++ closed, ?_, fun l h => (List.mem_append.mp h).elim (hl l) (hr l)⟩
    rw [List.flatMap_append, ← hc, hs]
    simp only [List.append_assoc]

private theorem write_escapes (s : Screen) (w : Nat) (b : UInt8) :
    (s.write w b).1.escapes = change s.escapes w (clean (s.escapes w) b).1 := by
  unfold Screen.write
  simp only
  split
  · rfl
  · rfl
  · split <;> rfl

private theorem type_escapes (s : Screen) (machines : Nat) (b : UInt8) :
    (s.type machines b).1.escapes = s.escapes := by
  simp only [Screen.type, Screen.turnTo]
  split <;> rfl

/-- Every stream that writes is one that there is. -/
def Known (steps : List Step) : Prop := ∀ w b, Step.write w b ∈ steps → w < streams

private theorem Kept.run {machines : Nat} {steps : List Step} :
    ∀ {s : Screen} {said : Nat → List UInt8} {sent : List UInt8}, Kept s said sent →
      s.focus ≤ machines → Known steps →
      Kept (s.run machines steps).1 (fun w => said w ++ shownOf (s.escapes w) (wrote w steps))
        (sent ++ (s.run machines steps).2.2) := by
  induction steps with
  | nil =>
    intro s said sent k _ _
    simpa [Screen.run, wrote, shownOf] using k
  | cons step steps ih =>
    intro s said sent k hm known
    have known' : Known steps := fun w b h => known w b (List.mem_cons_of_mem _ h)
    cases step with
    | write w b =>
      have := ih (k.write (known w b List.mem_cons_self) b)
        (by rw [write_keeps_focus]; exact hm) known'
      simp only [Screen.run, ← List.append_assoc]
      refine cast (congrArg (Kept _ · _) (funext fun x => ?_)) this
      rw [write_escapes]
      by_cases e : x = w
      · subst e
        simp [change_same, wrote, shows, shownOf]
      · simp [change_other _ _ e, wrote, Ne.symm e]
    | type b =>
      have := ih (k.type hm b)
        (by simp only [Screen.type, turnTo_focus]; exact (hear_small k.focus hm b).2) known'
      simp only [Screen.run, ← List.append_assoc]
      rw [type_escapes] at this
      exact this

private theorem kept_new : Kept Screen.new (fun _ => []) [] :=
  ⟨by decide, fun _ => Nat.zero_le _, fun _ => List.nil_suffix, fun _ _ h => (nomatch h), [], rfl,
    fun _ h => (nomatch h)⟩

/-- **Every row says whose it is.**  After any run from the start, the terminal was sent whole rows and perhaps
the beginning of one more.  What each says was said by the stream that its mark names, in one piece, and it is no
longer than a terminal's row.  So no machine can write what looks like a row of another's, or of Odo's. -/
theorem sent_rows (machines : Nat) {steps : List Step} (known : Known steps) :
    ∃ (lines : List Line) (last : List Line),
      (Screen.new.run machines steps).2.2 =
        lines.flatMap (·.bytes) ++ last.flatMap (fun l => mark l.stream l.goesOn ++ l.text) ∧
      last.length ≤ 1 ∧ ∀ l ∈ lines ++ last, l.Right fun w => shownOf .plain (wrote w steps) := by
  have k := kept_new.run (machines := machines) (Nat.zero_le _) known
  simp only [List.nil_append, show ∀ w, Screen.new.escapes w = .plain from fun _ => rfl] at k
  generalize (Screen.new.run machines steps).1 = s at k
  obtain ⟨lines, hs, hl⟩ := k.lines
  have right := k.row k.focus
  rw [hs]
  unfold Screen.last begun
  by_cases h0 : s.focus = 0
  · exact ⟨lines, [], by simp [h0], Nat.zero_le _, by simpa using hl⟩
  by_cases h1 : (s.rows s.focus).text = []
  · exact ⟨lines, [], by simp [h1], Nat.zero_le _, by simpa using hl⟩
  · refine ⟨lines, [⟨s.focus, (s.rows s.focus).goesOn, (s.rows s.focus).text⟩], by simp [h0, h1],
      Nat.le_refl _, fun l h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact hl l h
    · rw [List.mem_singleton.mp h]; exact right

private theorem mark_printable {w : Nat} (hw : w < streams) (goesOn : Bool) :
    ∀ c ∈ mark w goesOn, Printable c := by
  have key : ∀ w < 10, ∀ g : Bool, ∀ c ∈ mark w g, 32 ≤ c.toNat ∧ c.toNat ≤ 126 := by decide +kernel
  exact key w hw goesOn

/-- **No order reaches the terminal.**  Whatever the machines write, every byte that the terminal is sent is a
printable character of ASCII, or one of the two that end a row. -/
theorem sent_safe (machines : Nat) {steps : List Step} (known : Known steps) :
    ∀ b ∈ (Screen.new.run machines steps).2.2, Printable b ∨ b = 13 ∨ b = 10 := by
  obtain ⟨lines, last, hs, _, right⟩ := sent_rows machines known
  intro b hb
  rw [hs] at hb
  rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨l, hl, hb⟩ := List.mem_flatMap.mp hb
  · have r := right l (List.mem_append_left _ hl)
    simp only [Line.bytes] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inl (mark_printable r.stream _ b hb)
      · exact .inl (r.plain b hb)
    · exact .inr (by simpa [ending] using hb)
  · have r := right l (List.mem_append_right _ hl)
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl (mark_printable r.stream _ b hb)
    · exact .inl (r.plain b hb)

/-- While a machine is chosen, no other can write to the terminal. -/
theorem others_are_silent {s : Screen} {stream : Nat} (h0 : s.focus ≠ 0) (h1 : stream ≠ s.focus)
    (h2 : stream ≠ 0) (b : UInt8) : (s.write stream b).2 = [] := by
  have p : place s.focus stream = .nowhere := by simp [place, h0, h1, h2]
  unfold Screen.write
  simp only
  split
  · rfl
  · simp [Screen.finish, p]
  · split <;> simp [Screen.finish, Screen.add, p]

end Odo.Spec.Multiplexer
