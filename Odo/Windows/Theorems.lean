-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Windows.Refinement

/-!
# The windows on the screen: theorems
-/

namespace Odo.Spec.Windows

/-- A pixel of a picture is not one of its frame. -/
theorem Place.Shows.covers {p : Place} {x y : Nat} (h : p.Shows x y) : p.Covers x y := by
  unfold Place.Shows at h; unfold Place.Covers; omega

/-- What `among` answers, by the window in front that covers the pixel. -/
theorem among_eq (windows : List Window) (x y : Nat) :
    (among windows x y = .ground ∧ ∀ w ∈ windows, ¬ w.place.Covers x y) ∨
      ∃ front w behind, windows = front ++ w :: behind ∧
        (∀ f ∈ front, ¬ f.place.Covers x y) ∧ w.place.Covers x y ∧
        among windows x y = if w.place.Shows x y
          then .picture w.machine (x - w.place.x) (y - w.place.y) else .frame w.machine := by
  induction windows with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons w rest ih =>
    by_cases h : w.place.Covers x y
    · exact .inr ⟨[], w, rest, rfl, by simp, h, by simp [among, h]⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨front, v, behind, rfl, h1, h2, h3⟩
      · exact .inl ⟨by simpa [among, h] using h1, by simpa [h] using h2⟩
      · refine .inr ⟨w :: front, v, behind, rfl, ?_, h2, by simpa [among, h] using h3⟩
        simpa [h] using h1

/-- The window in front that covers a pixel is one window. -/
theorem first_unique {P : Window → Prop} {front front' behind behind' : List Window}
    {w w' : Window} (h : front ++ w :: behind = front' ++ w' :: behind')
    (hf : ∀ f ∈ front, ¬ P f) (hf' : ∀ f ∈ front', ¬ P f) (hw : P w) (hw' : P w') : w = w' := by
  induction front generalizing front' with
  | nil =>
    cases front' with
    | nil => simp at h; exact h.1
    | cons f _ => simp at h; exact absurd (h.1 ▸ hw) (hf' f (.head _))
  | cons f front ih =>
    cases front' with
    | nil => simp at h; exact absurd (h.1 ▸ hw') (hf f (.head _))
    | cons f' front' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih h.2 (fun g hg => hf g (.tail _ hg)) fun g hg => hf' g (.tail _ hg)

/-- **Every pixel has one owner**: `owner` draws it, and nobody else does. -/
theorem pixel_has_one_owner (windows : List Window) (x y : Nat) (o : Owner) :
    Draws windows x y o ↔ o = owner windows x y := by
  unfold owner
  by_cases hy : y < barHeight
  · have : ¬ barHeight ≤ y := by omega
    cases o <;> simp [Draws, hy, this]
  have hy' : barHeight ≤ y := by omega
  simp only [hy, ite_false]
  rcases among_eq windows x y with ⟨h1, h2⟩ | ⟨front, w, behind, rfl, h1, h2, h3⟩
  · have none : ∀ front w behind, windows = front ++ w :: behind → ¬ w.place.Covers x y := by
      rintro front w behind rfl; exact h2 w (by simp)
    rw [h1]
    cases o with
    | bar => simp [Draws, hy]
    | ground => simpa [Draws, hy'] using h2
    | frame i =>
      simp only [Draws, reduceCtorEq, iff_false]
      rintro ⟨_, f, w, b, e, _, _, c, _⟩; exact none f w b e c
    | picture i c l =>
      simp only [Draws, reduceCtorEq, iff_false]
      rintro ⟨_, f, w, b, e, _, _, s, _⟩; exact none f w b e s.covers
  · rw [h3]
    cases o with
    | bar => simp only [Draws, hy, false_iff]; split <;> simp
    | ground =>
      refine iff_of_false (fun h => h.2 w (by simp) h2) (by split <;> simp)
    | frame i =>
      constructor
      · rintro ⟨_, f, v, b, e, hf, rfl, c, s⟩
        obtain rfl := first_unique (P := fun w => w.place.Covers x y) e h1 hf h2 c
        rw [ite_eq_right s]
      · intro h
        split at h
        · cases h
        · next s => cases h; exact ⟨hy', front, w, behind, rfl, h1, rfl, h2, s⟩
    | picture i c l =>
      constructor
      · rintro ⟨_, f, v, b, e, hf, rfl, s, hx, hl⟩
        obtain rfl := first_unique (P := fun w => w.place.Covers x y) e h1 hf h2 s.covers
        rw [ite_eq_left s]; congr <;> omega
      · intro h
        split at h
        · next s =>
          cases h
          have s' := s
          unfold Place.Shows at s'
          exact ⟨hy', front, w, behind, rfl, h1, rfl, s, by omega, by omega⟩
        · cases h

/-- **The frame is Odo's**: where a machine's picture is seen, it is inside the picture's own
place, below the bar, and no window in front covers it.  So nothing that a machine draws is
seen in the bar, in a frame, its own included, or in front of another window that covers it. -/
theorem frame_is_ours {windows : List Window} {x y machine column line : Nat}
    (h : owner windows x y = .picture machine column line) :
    barHeight ≤ y ∧ ∃ front w behind, windows = front ++ w :: behind ∧
      (∀ f ∈ front, ¬ f.place.Covers x y) ∧ w.machine = machine ∧ w.place.Shows x y ∧
      column < w.place.width ∧ line < w.place.height := by
  obtain ⟨h1, f, w, b, h2, h3, h4, s, hx, hl⟩ :=
    (pixel_has_one_owner windows x y _).mpr h.symm
  have s' := s
  unfold Place.Shows at s'
  exact ⟨h1, f, w, b, h2, h3, h4, s, by omega, by omega⟩

/-- **The window in front is seen whole**: its picture and all of its frame. -/
theorem front_is_whole {s : Screen} {w : Window} (rest : List Window) (hf : w.place.Fits s)
    {x y : Nat} (h : w.place.Covers x y) :
    x < s.width ∧ y < s.height ∧ owner (w :: rest) x y =
      if w.place.Shows x y then .picture w.machine (x - w.place.x) (y - w.place.y)
      else .frame w.machine := by
  have h' := h
  unfold Place.Covers at h'
  unfold Place.Fits at hf
  refine ⟨by omega, by omega, ?_⟩
  have hy : ¬ y < barHeight := by omega
  simp [owner, hy, among, h]

/-- A picture that fits where it is wanted is put there. -/
theorem place_of_fits {s : Screen} {p : Place} (h : p.Fits s) :
    s.place p.x p.y p.width p.height = p := by
  unfold Place.Fits at h
  have h1 : max 1 (min p.width (s.width - 2 * edge)) = p.width := by omega
  have h2 : max 1 (min p.height (s.height - (barHeight + titleHeight + edge))) = p.height := by
    omega
  simp only [Screen.place, h1, h2]
  congr <;> omega

/-- A window shows no more than there is of its picture. -/
theorem place_le (s : Screen) (x y width height : Nat) :
    (s.place x y width height).width ≤ max 1 width ∧
      (s.place x y width height).height ≤ max 1 height := by
  simp only [Screen.place]; omega

/-! ## The steps keep a desk -/

/-- An empty desk on a usable screen. -/
theorem Desk.Kept.empty {s : Screen} (h : s.Usable) : Desk.Kept ⟨s, []⟩ :=
  ⟨h, by simp, by simp⟩

/-- Closing a window. -/
theorem Desk.Kept.close {d : Desk} (h : d.Kept) (machine : Nat) : (d.close machine).Kept :=
  ⟨h.usable, fun w hw => h.fits w (List.mem_filter.mp hw).1,
    h.once.sublist (List.filter_sublist.map _)⟩

/-- Opening one. -/
theorem Desk.Kept.open {d : Desk} (h : d.Kept) (machine x y width height : Nat) :
    (d.open machine x y width height).Kept := by
  refine ⟨h.usable, ?_, ?_⟩
  · simp only [Desk.open, List.forall_mem_cons]
    exact ⟨Odo.Refinement.Windows.place_fits h.usable _ _ _ _, (h.close machine).fits⟩
  · simp only [Desk.open, List.map_cons, List.nodup_cons]
    exact ⟨by simp [Desk.close], (h.close machine).once⟩

/-- Moving one. -/
theorem Desk.Kept.move {d : Desk} (h : d.Kept) (machine x y width height : Nat) :
    (d.move machine x y width height).Kept := by
  refine ⟨h.usable, ?_, ?_⟩
  · simp only [Desk.move, List.mem_map]
    rintro _ ⟨w, hw, rfl⟩
    split
    · exact Odo.Refinement.Windows.place_fits h.usable _ _ _ _
    · exact h.fits w hw
  · have : ((d.move machine x y width height).windows.map (·.machine)) =
        d.windows.map (·.machine) := by
      simp only [Desk.move, List.map_map]
      refine List.map_congr_left fun w _ => ?_
      simp only [Function.comp]; split <;> simp_all
    rw [this]; exact h.once

/-- Raising one keeps the windows, in front and behind, and keeps the desk. -/
theorem Desk.raise_perm (d : Desk) (machine : Nat) :
    (d.raise machine).windows.Perm d.windows :=
  List.filter_append_perm (fun w : Window => w.machine == machine) d.windows

/-- So the desk is kept. -/
theorem Desk.Kept.raise {d : Desk} (h : d.Kept) (machine : Nat) : (d.raise machine).Kept :=
  ⟨h.usable, fun w hw => h.fits w ((d.raise_perm machine).mem_iff.mp hw),
    ((d.raise_perm machine).map _).nodup_iff.mpr h.once⟩

end Odo.Spec.Windows

namespace Odo.Refinement.Windows

open Odo.Spec.Windows

/-- A window has four such columns. -/
theorem ends_length (windows : List Window) : (ends windows).length = 4 * windows.length := by
  induction windows with
  | nil => rfl
  | cons w rest ih =>
    rw [ends, List.flatMap_cons, List.length_append]
    show 4 + (ends rest).length = 4 * (rest.length + 1)
    omega

/-- **Drawing a line ends**: what is drawn in one go ends at a column where a window or its
picture begins or ends, or at the end of the line.  So fewer such columns are left after each
go, and a line takes at most four for each window and one more. -/
theorem goes_bounded {windows : List Window} {width x last : Nat} (hx : x < last)
    (h : last = width ∨ last ∈ ends windows) :
    ((width :: ends windows).filter (last < ·)).length <
        ((width :: ends windows).filter (x < ·)).length ∧
      (width :: ends windows).length = 4 * windows.length + 1 := by
  constructor
  · have mem : last ∈ (width :: ends windows).filter (x < ·) := by
      simpa [hx] using h
    have e : (width :: ends windows).filter (last < ·) =
        ((width :: ends windows).filter (x < ·)).filter (last < ·) := by
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases h : last < a
      · simp [h, Nat.lt_trans hx h]
      · simp [h]
    rw [e]
    refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun h => ?_
    have := List.length_filter_eq_length_iff.mp h last mem
    simp at this
  · rw [List.length_cons, ends_length]

end Odo.Refinement.Windows
