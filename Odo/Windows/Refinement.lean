-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Windows.Impl
import Odo.Windows.Spec

/-!
# The windows on the screen: the core meets its specification

`ask` is the loop that `rust/odo-core-windows` runs over the windows.  `ask_correct`
says that it names the owner of the pixel it is asked about, and that the column it
gives is right: up to there the same one draws, a picture with its next columns.
-/

namespace Odo.Refinement.Windows

open Odo.Spec.Windows

/-! ## Places -/

/-- The number of a place's word. -/
noncomputable def number (p : Place) : Nat :=
  p.x + p.y * 2 ^ 16 + p.width * 2 ^ 32 + p.height * 2 ^ 48

/-- The numbers are ones that a screen's place can have. -/
def Small (p : Place) : Prop := p.x + p.width ≤ 4096 ∧ p.y + p.height ≤ 4096

/-- A place that fits is small. -/
theorem small_of_fits {p : Place} {s : Screen} (hs : s.Usable) (h : p.Fits s) : Small p := by
  unfold Screen.Usable at hs; unfold Place.Fits at h; unfold Small; omega

/-- The four numbers of a place's word. -/
theorem fields {w : UInt64} {p : Place} (hw : w.toNat = number p) (h : Small p) :
    (w &&& 0xffff).toNat = p.x ∧ ((w >>> 16) &&& 0xffff).toNat = p.y ∧
      ((w >>> 32) &&& 0xffff).toNat = p.width ∧ (w >>> 48).toNat = p.height := by
  unfold Small at h; unfold number at hw
  have mask : ∀ a : UInt64, (a &&& 0xffff).toNat = a.toNat % 65536 := fun a => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  have shift : ∀ k : UInt64, k.toNat < 64 → (w >>> k).toNat = w.toNat / 2 ^ k.toNat :=
    fun k hk => by
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  rw [mask, mask, mask, shift 16 (by decide), shift 32 (by decide), shift 48 (by decide), hw]
  simp only [UInt64.reduceToNat, Nat.reducePow]
  have h32 : (p.x + p.y * 65536 + p.width * 4294967296 + p.height * 281474976710656) /
      4294967296 = p.width + p.height * 65536 := by omega
  rw [h32]
  omega

/-- The core's smaller word. -/
theorem least_toNat (a b : UInt64) : (Core.Windows.least a b).toNat = min a.toNat b.toNat := by
  unfold Core.Windows.least
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega

/-- And its larger one. -/
theorem most_toNat (a b : UInt64) : (Core.Windows.most a b).toNat = max a.toNat b.toNat := by
  unfold Core.Windows.most
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega

/-- The core's test of a screen's size. -/
theorem screen_iff (width height : UInt64) :
    Core.Windows.screen width height = 1 ↔ Screen.Usable ⟨width.toNat, height.toNat⟩ := by
  unfold Core.Windows.screen Screen.Usable
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  split <;> simp_all [and_assoc]

/-- A place on a usable screen fits it, whatever was wanted. -/
theorem place_fits {s : Screen} (hs : s.Usable) (x y width height : Nat) :
    (s.place x y width height).Fits s := by
  unfold Screen.Usable at hs
  simp only [Place.Fits, Screen.place, edge, barHeight, titleHeight]; omega

/-- **Refinement**, for a place. -/
theorem place_eq {width height : UInt64} (hs : Screen.Usable ⟨width.toNat, height.toNat⟩)
    (x y w h : UInt64) :
    (Core.Windows.place width height x y w h).toNat =
      number (Screen.place ⟨width.toNat, height.toNat⟩ x.toNat y.toNat w.toNat h.toNat) := by
  unfold Screen.Usable at hs
  simp only at hs
  have sub : ∀ a b : UInt64, b.toNat ≤ a.toNat → (a - b).toNat = a.toNat - b.toNat :=
    fun a b hab => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hab)
  have w8 : (width - 8).toNat = width.toNat - 8 := sub _ _ (by show 8 ≤ _; omega)
  have h48 : (height - 48).toNat = height.toNat - 48 := sub _ _ (by show 48 ≤ _; omega)
  have w4 : (width - 4).toNat = width.toNat - 4 := sub _ _ (by show 4 ≤ _; omega)
  have h4 : (height - 4).toNat = height.toNat - 4 := sub _ _ (by show 4 ≤ _; omega)
  simp only [Core.Windows.place, Screen.place, number, edge, barHeight, titleHeight]
  generalize hW : Core.Windows.most 1 (Core.Windows.least w (width - 8)) = W
  generalize hH : Core.Windows.most 1 (Core.Windows.least h (height - 48)) = H
  have eW : W.toNat = max 1 (min w.toNat (width.toNat - 2 * 4)) := by
    rw [← hW, most_toNat, least_toNat, w8]; rfl
  have eH : H.toNat = max 1 (min h.toNat (height.toNat - (24 + 20 + 4))) := by
    rw [← hH, most_toNat, least_toNat, h48]; rfl
  rw [← eW, ← eH]
  have eX : (Core.Windows.most 4 (Core.Windows.least x (width - 4 - W))).toNat =
      max 4 (min x.toNat (width.toNat - 4 - W.toNat)) := by
    rw [most_toNat, least_toNat, sub _ _ (by omega), w4]; rfl
  have eY : (Core.Windows.most 44 (Core.Windows.least y (height - 4 - H))).toNat =
      max (24 + 20) (min y.toNat (height.toNat - 4 - H.toNat)) := by
    rw [most_toNat, least_toNat, sub _ _ (by omega), h4]; rfl
  simp only [UInt64.toNat_add, UInt64.toNat_mul, eX, eY, UInt64.reduceToNat]
  omega

/-! ## A pixel's owner -/

/-- What the core says of one window, for the pixels of a line from `x` on.  `limit` is the
column that the windows before it left. -/
theorem look_correct {x y limit place : UInt64} {p : Place} (hp : place.toNat = number p)
    (h : Small p) (hx : x.toNat < limit.toNat) (hl : limit.toNat ≤ 4096) (hy : y.toNat < 4096) :
    ∃ m, x.toNat < m ∧ m ≤ limit.toNat ∧
      (m = limit.toNat ∨ m + edge = p.x ∨ m = p.x ∨ m = p.x + p.width ∨
        m = p.x + p.width + edge) ∧
      ((¬ p.Covers x.toNat y.toNat ∧ (Core.Windows.look x y limit place).toNat = m ∧
          ∀ n, x.toNat + n < m → ¬ p.Covers (x.toNat + n) y.toNat) ∨
        (p.Covers x.toNat y.toNat ∧ ¬ p.Shows x.toNat y.toNat ∧
          (Core.Windows.look x y limit place).toNat = 2 ^ 16 + m ∧
          ∀ n, x.toNat + n < m → p.Covers (x.toNat + n) y.toNat ∧
            ¬ p.Shows (x.toNat + n) y.toNat) ∨
        (p.Shows x.toNat y.toNat ∧ (Core.Windows.look x y limit place).toNat =
            2 * 2 ^ 16 + m + (x.toNat - p.x) * 2 ^ 32 + (y.toNat - p.y) * 2 ^ 48 ∧
          ∀ n, x.toNat + n < m → p.Shows (x.toNat + n) y.toNat)) := by
  obtain ⟨f1, f2, f3, f4⟩ := fields hp h
  unfold Core.Windows.look
  generalize place &&& 0xffff = left at *
  generalize (place >>> 16) &&& 0xffff = top at *
  generalize (place >>> 32) &&& 0xffff = width at *
  generalize place >>> 48 = height at *
  unfold Small at h
  have a1 : (left + width).toNat = p.x + p.width := by rw [UInt64.toNat_add]; omega
  have a2 : (top + height).toNat = p.y + p.height := by rw [UInt64.toNat_add]; omega
  simp only
  generalize left + width = right at *
  generalize top + height = bottom at *
  have b1 : (y + 20).toNat = y.toNat + 20 := by
    rw [UInt64.toNat_add]; show (_ + 20) % _ = _; omega
  have b2 : (bottom + 4).toNat = p.y + p.height + 4 := by
    rw [UInt64.toNat_add]; show (_ + 4) % _ = _; omega
  have b3 : (right + 4).toNat = p.x + p.width + 4 := by
    rw [UInt64.toNat_add]; show (_ + 4) % _ = _; omega
  have b4 : (x + 4).toNat = x.toNat + 4 := by
    rw [UInt64.toNat_add]; show (_ + 4) % _ = _; omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    b1, b2, b3, b4, f1, f2, a1, a2]
  have flag : ∀ m : UInt64, m.toNat ≤ 4096 → (0x10000 + m).toNat = 2 ^ 16 + m.toNat := by
    intro m hm; rw [UInt64.toNat_add]; show (65536 + _) % _ = _; omega
  simp only [Place.Covers, Place.Shows, edge, titleHeight]
  split
  · exact ⟨limit.toNat, hx, Nat.le_refl _, .inl rfl, .inl ⟨by omega, rfl, by omega⟩⟩
  split
  · have e : (Core.Windows.least limit (left - 4)).toNat = min limit.toNat (p.x - 4) := by
      rw [least_toNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
        (by show 4 ≤ _; omega)), f1]; rfl
    exact ⟨min limit.toNat (p.x - 4), by omega, by omega, by omega, .inl ⟨by omega, e, by omega⟩⟩
  split
  · have e := least_toNat limit (right + 4)
    rw [b3] at e
    exact ⟨min limit.toNat (p.x + p.width + 4), by omega, by omega, by omega, .inr (.inl ⟨by omega, by omega,
      (flag _ (by omega)).trans (by rw [e]), by omega⟩)⟩
  split
  · have e := least_toNat limit left
    rw [f1] at e
    exact ⟨min limit.toNat p.x, by omega, by omega, by omega, .inr (.inl ⟨by omega, by omega,
      (flag _ (by omega)).trans (by rw [e]), by omega⟩)⟩
  · have e := least_toNat limit right
    rw [a1] at e
    refine ⟨min limit.toNat (p.x + p.width), by omega, by omega, by omega,
      .inr (.inr ⟨by omega, ?_, by omega⟩)⟩
    · have e1 : (x - left).toNat = x.toNat - p.x := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), f1]
      have e2 : (y - top).toNat = y.toNat - p.y := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), f2]
      simp only [UInt64.toNat_add, UInt64.toNat_mul, e, e1, e2, UInt64.reduceToNat]
      omega

/-- Looks at the windows in turn, from an answer that names none, until one covers the pixel.
Gives the last answer and the number of windows passed. -/
noncomputable def search (x y : UInt64) : UInt64 → List UInt64 → UInt64 × Nat
  | answer, [] => (answer, 0)
  | answer, place :: rest =>
    let next := Core.Windows.look x y answer place
    if next < 0x10000 then
      let found := search x y next rest
      (found.1, found.2 + 1)
    else (next, 0)

/-- Asks who draws the pixel in column `x` of line `y`. -/
noncomputable def ask (screenWidth x y : UInt64) (places : List UInt64) : UInt64 × Nat :=
  let first := Core.Windows.start screenWidth y
  if first < 0x10000 then search x y first places else (first, 0)

/-- The owner that an answer names, when `windows` were asked. -/
noncomputable def named (windows : List Window) (found : UInt64 × Nat) : Owner :=
  let answer := found.1.toNat
  let machine := ((windows[found.2]?).map (·.machine)).getD 0
  match answer / 2 ^ 16 % 2 ^ 16 with
  | 0 => .ground
  | 1 => .frame machine
  | 2 => .picture machine (answer / 2 ^ 32 % 2 ^ 16) (answer / 2 ^ 48)
  | _ => .bar

/-- The columns where a window or its picture begins or ends. -/
noncomputable def ends (windows : List Window) : List Nat :=
  windows.flatMap fun w =>
    [w.place.x - edge, w.place.x, w.place.x + w.place.width, w.place.x + w.place.width + edge]

/-- What `search` finds. -/
theorem search_correct {x y : UInt64} (hy : y.toNat < 4096) (windows : List Window)
    (places : List UInt64) (hp : places.map UInt64.toNat = windows.map (number ·.place))
    (hs : ∀ w ∈ windows, Small w.place) (limit : UInt64) (hx : x.toNat < limit.toNat)
    (hl : limit.toNat ≤ 4096) :
    let found := search x y limit places
    let last := found.1.toNat % 2 ^ 16
    named windows found = among windows x.toNat y.toNat ∧ x.toNat < last ∧
      last ≤ limit.toNat ∧ (last = limit.toNat ∨ last ∈ ends windows) ∧
      ∀ n, x.toNat + n < last →
        among windows (x.toNat + n) y.toNat = (among windows x.toNat y.toNat).right n := by
  induction windows generalizing places limit with
  | nil =>
    cases places with
    | nil =>
      have e1 : limit.toNat % 2 ^ 16 = limit.toNat := by omega
      have e2 : limit.toNat / 2 ^ 16 % 2 ^ 16 = 0 := by omega
      simp [search, named, among, e1, e2, hx, Owner.right]
    | cons => simp at hp
  | cons w rest ih =>
    cases places with
    | nil => simp at hp
    | cons place places =>
      simp only [List.map_cons, List.cons.injEq] at hp
      obtain ⟨m, h1, h2, h3, h4⟩ := look_correct hp.1 (hs w (.head _)) hx hl hy
      have he : m = limit.toNat ∨ m ∈ ends (w :: rest) := by
        simp only [ends, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil]
        omega
      simp only [search]
      generalize Core.Windows.look x y limit place = next at *
      rcases h4 with ⟨c, e, k⟩ | ⟨c, d, e, k⟩ | ⟨d, e, k⟩
      · subst e
        rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by show _ < 65536; omega))]
        dsimp only
        obtain ⟨g1, g2, g3, g4, g5⟩ := ih places hp.2 (fun v hv => hs v (.tail _ hv)) next h1
          (by omega)
        refine ⟨?_, g2, by omega, ?_, fun n hn => ?_⟩
        · simpa [among, c, named] using g1
        · rcases g4 with g4 | g4
          · rw [g4]; exact he
          · exact .inr (List.mem_append_right _ g4)
        · have := g5 n hn
          simpa [among, c, k n (by omega)] using this
      · have big : ¬ next < 0x10000 := by
          rw [UInt64.lt_iff_toNat_lt, e]; show ¬ _ < 65536; omega
        have e1 : next.toNat % 2 ^ 16 = m := by omega
        have e2 : next.toNat / 2 ^ 16 % 2 ^ 16 = 1 := by omega
        simp only [big, ite_false, e1]
        refine ⟨by simp [named, among, c, d, e2], h1, h2, he, fun n hn => ?_⟩
        simp [among, c, d, (k n hn).1, (k n hn).2, Owner.right]
      · have covers : ∀ i j, w.place.Shows i j → w.place.Covers i j := by
          intro i j; unfold Place.Shows Place.Covers; omega
        have small := hs w (.head _)
        have d' := d
        unfold Place.Shows at d'
        unfold Small at small
        have big : ¬ next < 0x10000 := by
          rw [UInt64.lt_iff_toNat_lt, e]; show ¬ _ < 65536; omega
        have e1 : next.toNat % 2 ^ 16 = m := by omega
        have e2 : next.toNat / 2 ^ 16 % 2 ^ 16 = 2 := by omega
        have e3 : next.toNat / 2 ^ 32 % 2 ^ 16 = x.toNat - w.place.x := by omega
        have e4 : next.toNat / 2 ^ 48 = y.toNat - w.place.y := by omega
        simp only [big, ite_false, e1]
        refine ⟨by simp [named, among, d, covers _ _ d, e2, e3, e4], h1, h2, he, fun n hn => ?_⟩
        have sh := k n hn
        simp only [among, d, covers _ _ d, sh, covers _ _ sh, ite_true, Owner.right]
        congr 1; omega

/-- **Refinement**, for a pixel: `ask` names its owner.  Up to the column it gives, which
is on the screen, the same one draws, a picture with its next columns, and something ends
there: the line, or a window or its picture. -/
theorem ask_correct {width x y : UInt64} (hw : width.toNat ≤ 4096) (hx : x.toNat < width.toNat)
    (hy : y.toNat < 4096) {windows : List Window} {places : List UInt64}
    (hp : places.map UInt64.toNat = windows.map (number ·.place))
    (hs : ∀ w ∈ windows, Small w.place) :
    let found := ask width x y places
    let last := found.1.toNat % 2 ^ 16
    named windows found = owner windows x.toNat y.toNat ∧ x.toNat < last ∧
      last ≤ width.toNat ∧ (last = width.toNat ∨ last ∈ ends windows) ∧
      ∀ n, x.toNat + n < last →
        owner windows (x.toNat + n) y.toNat = (owner windows x.toNat y.toNat).right n := by
  unfold ask Core.Windows.start
  by_cases h : y < 24
  · have h' : y.toNat < barHeight := UInt64.lt_iff_toNat_lt.mp h
    have e : (0x30000 + width).toNat = 3 * 2 ^ 16 + width.toNat := by
      rw [UInt64.toNat_add]; show (196608 + _) % _ = _; omega
    have big : ¬ (0x30000 + width) < 0x10000 := by
      rw [UInt64.lt_iff_toNat_lt, e]; show ¬ _ < 65536; omega
    have e1 : (0x30000 + width).toNat % 2 ^ 16 = width.toNat := by omega
    have e2 : (0x30000 + width).toNat / 2 ^ 16 % 2 ^ 16 = 3 := by omega
    simp only [h, ite_true, big, ite_false, e1]
    refine ⟨by simp only [named, owner, h', ite_true, e2], hx, Nat.le_refl _, by simp, fun n _ => ?_⟩
    simp [owner, h', Owner.right]
  · have h' : ¬ y.toNat < barHeight := fun c => h (UInt64.lt_iff_toNat_lt.mpr c)
    have small : width < 0x10000 := UInt64.lt_iff_toNat_lt.mpr (by show _ < 65536; omega)
    simp only [h, small, ite_true, ite_false, owner, h']
    exact search_correct hy windows places hp hs width hx hw

end Odo.Refinement.Windows
