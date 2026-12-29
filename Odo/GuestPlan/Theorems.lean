-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.GuestPlan.Spec
import Odo.Manifest.Theorems

/-!
# A guest's plan: theorems

Each machine of a well-formed manifest has a plan, and the plan's board is one that a guest can
have, wherever its images go outside of the pools.
-/

namespace Odo.Spec.GuestPlan

open Odo.Spec.Manifest

/-- Every machine has a plan. -/
theorem plan_isSome {m : Manifest} (w : m.WellFormed) {i : Nat} {k : Machine}
    (hk : m.machines[i]? = some k) : (plan m i).isSome := by
  have h := (w.machines k (List.mem_of_getElem? hk)).2.1.1
  simp [plan, hk, List.getElem?_eq_getElem h]

/-- An image that a machine names is there. -/
theorem named_isSome {m : Manifest} {x : UInt64} (h : x.toNat ≤ m.images.length) (h0 : x ≠ 0) :
    (named m x).isSome := by
  have : x.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  rw [named, ite_eq_right h0, List.getElem?_eq_getElem (by omega)]
  rfl

/-- The pool that begins at a place is the region found there. -/
theorem poolAt_eq {place : Nat} {before after : List Region} {r : Region} (offset : Nat)
    (ho : offset + lengthOf before = place) (hr : r.use = 1)
    (hl : ∀ x ∈ before, 0 < x.length.toNat) :
    poolAt place offset (before ++ r :: after) = r.length.toNat := by
  induction before generalizing offset with
  | nil => simp [poolAt, lengthOf] at *; simp [ho, hr]
  | cons a l ih =>
    have h1 := hl a (.head _)
    have h2 : lengthOf (a :: l) = a.length.toNat + lengthOf l := by simp [lengthOf]
    rw [List.cons_append, poolAt, ite_eq_right (by omega)]
    exact ih _ (by omega) fun x hx => hl x (.tail _ hx)

/-- RAM is made of regions of the manifest. -/
theorem mem_ramOf {m : Manifest} {i : Nat} {r : Region} (h : r ∈ m.ramOf i) : r ∈ m.regions :=
  (List.mem_filter.mp h).1

/-- RAM is whole pages. -/
theorem lengthOf_pages {regions : List Region} (h : ∀ r ∈ regions, r.length.toNat % 4096 = 0) :
    lengthOf regions % 4096 = 0 := by
  induction regions with
  | nil => rfl
  | cons a l ih =>
    have h1 := h a (.head _)
    have h2 := ih fun r hr => h r (.tail _ hr)
    have : lengthOf (a :: l) = a.length.toNat + lengthOf l := by simp [lengthOf]
    omega

/-- A machine with a window has room for its pictures. -/
theorem picturesOf_ne_zero {m : Manifest} (w : m.WellFormed) {i : Nat} {v : Window}
    (hv : v ∈ m.windows) (hi : v.machine.toNat = i) : m.picturesOf i ≠ 0 := by
  unfold Manifest.picturesOf
  cases h : m.windows.find? (·.machine.toNat == i) with
  | none => exact absurd (List.find?_eq_none.mp h v hv) (by simp [hi])
  | some u =>
    obtain ⟨r, hr, _⟩ := w.pictures u (List.mem_of_find?_eq_some h)
    have := (w.regions r (List.mem_of_getElem? hr)).2.2.2.2.1
    simp only [hr, ne_eq, ← UInt64.toNat_inj]
    show ¬ _ = 0; omega

/-- **The window's pool is what a board can have**, and holds every picture that is kept. -/
theorem windowPool_fits {m : Manifest} (w : m.WellFormed) {i : Nat} {k : Machine}
    (hk : m.machines[i]? = some k) :
    windowPool m i % 0x200000 = 0 ∧ windowPool m i ≤ 0x40000000 ∧
      (m.picturesOf i).toNat ≤ windowPool m i ∧
      (m.picturesOf i ≠ 0 →
        Board.windowPlace + windowPool m i ≤ lengthOf (m.ramOf i)) := by
  unfold windowPool
  by_cases h0 : m.picturesOf i = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    have hc : k.common = false := by
      cases hc : k.common
      · rfl
      · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := w.common_there hk hc
        exact absurd h h0
    obtain ⟨b, r, t, e, h1, h2, h3⟩ := w.pool_there hk hc (.inr (.inr (.inr (.inr (.inr ⟨rfl, h0⟩)))))
    have pos : ∀ x ∈ b, 0 < x.length.toNat := fun x hx =>
      (w.regions x (mem_ramOf (e ▸ List.mem_append_left _ hx))).2.2.2.2.1
    have size : lengthOf (m.ramOf i) = lengthOf b + r.length.toNat + lengthOf t := by
      rw [e]; simp [lengthOf]; omega
    rw [size, e, poolAt_eq 0 (by omega) h2 pos]
    unfold Machine.OwnPool at h3
    simp only [Board.windowPlace, Board.variablesPlace, Board.variablesPoolSize, Board.socketPlace, Board.socketPoolSize, Board.entropyPlace, Board.terminalPlace, Board.poolSize,
      Board.networkPoolSize, Board.terminalPoolSize, Board.entropyPoolSize] at *
    omega

/-- **The common pool is what a board can have**: whole pages, at most 1 GiB, and only of a
machine with a device and without a window. -/
theorem commonPool_fits {m : Manifest} (w : m.WellFormed) {i : Nat} {k : Machine}
    (hk : m.machines[i]? = some k) :
    commonPool m i k % 4096 = 0 ∧ commonPool m i k ≤ Board.mostCommon ∧
      (commonPool m i k ≠ 0 → k.served = true ∧ windowPool m i = 0) := by
  unfold commonPool
  cases hc : k.common
  · exact ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩
  · obtain ⟨b, r, t, e, ho, hu, hd, hp, hl, _⟩ := w.common_there hk hc
    have pages : r.length.toNat % 4096 = 0 :=
      (w.regions r (mem_ramOf (e ▸ List.mem_append_right _ (.head _)))).2.2.2.1
    have pos : ∀ x ∈ b, 0 < x.length.toNat := fun x hx =>
      (w.regions x (mem_ramOf (e ▸ List.mem_append_left _ hx))).2.2.2.2.1
    rw [ite_eq_left rfl, e, poolAt_eq 0 (by omega) hu pos]
    exact ⟨pages, hl, fun _ => ⟨hd, by unfold windowPool; rw [ite_eq_left hp]⟩⟩

/-- **A plan's board is one that a guest can have**, if the initial file system is put in RAM
beyond the pools, and the command line is a text that a kernel takes. -/
theorem board_valid {m : Manifest} (w : m.WellFormed) {i : Nat} {p : Plan}
    (hp : plan m i = some p) {start stop : UInt64} {line : List UInt8}
    (h1 : (p.board start stop line).poolsEnd ≤ start.toNat) (h2 : start.toNat ≤ stop.toNat)
    (h3 : stop.toNat ≤ Board.ramBase + p.ramSize) (h4 : line.length < 2048)
    (h5 : (0 : UInt8) ∉ line) : (p.board start stop line).Valid := by
  unfold plan at hp
  split at hp
  · cases hp
  · next k hk =>
    obtain ⟨kernel, _, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨r1, ⟨r2, _⟩, _⟩ := w.ram i k hk
    obtain ⟨q1, q2⟩ := w.processors i k hk
    obtain ⟨w1, w2, w3, _⟩ := windowPool_fits w hk
    obtain ⟨c1, c2, c3⟩ := commonPool_fits w hk
    have pages := lengthOf_pages (regions := m.ramOf i) fun r hr =>
      (w.regions r (mem_ramOf hr)).2.2.2.1
    have hm : mostRam = 548682072064 := rfl
    have hb : Board.ramBase = 1073741824 := rfl
    have size : (UInt64.ofNat (lengthOf (m.ramOf i))).toNat = lengthOf (m.ramOf i) := by
      rw [UInt64.toNat_ofNat']; omega
    have pool : (UInt64.ofNat (windowPool m i)).toNat = windowPool m i := by
      rw [UInt64.toNat_ofNat']; omega
    have shared : (UInt64.ofNat (commonPool m i k)).toNat = commonPool m i k := by
      unfold Board.mostCommon at c2
      rw [UInt64.toNat_ofNat']; omega
    unfold mostProcessors at q2
    have base : Board.ramBase ≤ start.toNat := by
      refine Nat.le_trans ?_ h1
      have first : ∀ g : Board.Guest, Board.ramBase ≤ g.commonStart.toNat := fun g => by
        unfold Board.Guest.commonStart; split <;> decide
      unfold Board.Guest.poolsEnd; split <;> try split
      · exact Nat.le_trans (first _) (Nat.le_add_right _ _)
      all_goals omega
    refine ⟨⟨q1, by show m.processorsOf i ≤ 8; omega⟩, ?_, ⟨base, h2, ?_⟩, h1, ?_, ?_, ?_, ?_, h4,
      h5⟩
    · simp only [Plan.board, size, hb]; omega
    · simp only [Plan.board, size]; exact h3
    · simp only [Plan.board, pool]; exact ⟨w1, w2⟩
    · intro hears
      obtain ⟨v, hv, hi⟩ := List.any_eq_true.mp hears
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      have h0 := picturesOf_ne_zero w hv hi.1
      simp only [Board.Guest.shown, Plan.board, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, pool]
      rw [ne_eq, ← UInt64.toNat_inj] at h0
      show ¬ _ = 0; change ¬ _ = 0 at h0; omega
    · simp only [Plan.board, shared]; exact ⟨c1, c2⟩
    · intro hne
      simp only [Plan.board, ne_eq, ← UInt64.toNat_inj, shared] at hne ⊢
      obtain ⟨hd, hw⟩ := c3 hne
      exact ⟨hd, by rw [hw]; rfl⟩

end Odo.Spec.GuestPlan
