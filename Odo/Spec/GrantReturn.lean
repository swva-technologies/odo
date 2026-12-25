-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.GrantSafety
import Cada.Theorems.Admission

/-!
# Grants: return and reuse

* `regrant_after_reset`: memory that was granted is granted again, to anybody, only
  after its revoke and then its reset were committed.
* `returnAll_restores`: a domain that returns everything, and joins what was divided,
  has the reserve it started with, so all its bytes, ids and slots again, and is admitted
  exactly the demands it was then.
* `ask_accepts_iff`: whatever is granted, a demand is admitted exactly when its ids and
  its slots are left, with two of each for every split it can need, and some arrangement
  of its blocks is free, so it is refused only when it has to be.
* `ask_accepts_iff_tidy`: once `tidy` has no merge to name, that number of splits is the
  exact one, so nothing is set aside that will not be used.
* `ask_accepts_iff_counted`: with nothing granted, the same by counting bytes.
-/

namespace Odo.Spec.Grant

open Cada (Block)

/-! ## A block is held until its reset -/

namespace Reserve

/-- Somebody holds block `b`. -/
def Holds (r : Reserve) (b : Block) : Prop := ∃ g ∈ r.grants, g.block = b

/-- Somebody holds block `b`, and the kernel has revoked it. -/
def Revoked (r : Reserve) (b : Block) : Prop := ∃ g ∈ r.grants, g.block = b ∧ g.revoked = true

/-- Two grants of one block are one grant. -/
theorem Invariant.unique {r : Reserve} (h : r.Invariant) {a b : Grant} (ha : a ∈ r.grants)
    (hb : b ∈ r.grants) (he : a.block = b.block) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp h.pairwise
  have no : ∀ b : Block, ¬ b.Disjoint b := fun b hd => by
    have := Nat.two_pow_pos b.order
    simp only [Block.Disjoint, Block.stop, Block.size] at hd
    omega
  rcases Nat.lt_trichotomy i j with hlt | rfl | hlt
  · exact absurd (he ▸ hp i j hi hj hlt) (no _)
  · rfl
  · exact absurd (he ▸ hp j i hj hi hlt) (no _)

theorem commit_done {r : Reserve} {step : Step} (h : (r.exec (.commit step)).2 = .done) :
    r.commit step = .ok (r.exec (.commit step)).1 := by
  simp only [exec] at h ⊢
  split at h
  · rename_i hc; simp [hc]
  · cases h

/-- The only call that ends a holding is an accepted commit of the block's reset,
and by then the block is revoked. -/
theorem lost_by_reset {r : Reserve} (h : r.Invariant) {b : Block} (hb : r.Holds b)
    {req : Request} (hn : ¬ (r.exec req).1.Holds b) :
    req = .commit (.reset b) ∧ (r.exec req).2 = .done ∧ r.Revoked b := by
  have same : (r.exec req).1.grants = r.grants → False := fun e => hn (by
    unfold Holds at *; rwa [e])
  cases req with
  | ask needs =>
    refine (same ?_).elim
    simp only [exec]
    split
    · rename_i ha; exact (ask_spec h ha).2.2.1
    · rfl
  | next => exact (same (by simp only [exec]; split <;> rfl)).elim
  | giveBack c => exact (same (by simp only [exec]; split <;> rfl)).elim
  | abort step => exact (same rfl).elim
  | giveUp => exact (same (giveUp_same r).2.1).elim
  | tidy => exact (same (by simp only [exec]; split <;> rfl)).elim
  | commit step =>
    rcases hc : r.commit step with e | r'
    · exact (same (by simp [exec, hc])).elim
    have he : r.exec (.commit step) = (r', .done) := by simp [exec, hc]
    rw [he] at hn same ⊢
    obtain ⟨-, -, hs⟩ := commit_spec h hc
    obtain ⟨g, hg, rfl⟩ := hb
    cases step with
    | take c =>
      obtain ⟨n, rest, -, -, -, -, hg'⟩ := hs
      exact absurd ⟨g, by rw [hg']; exact List.mem_cons_of_mem _ hg, rfl⟩ hn
    | split c | merge c => exact (same hs.2).elim
    | revoke c =>
      refine absurd ⟨if g.block = c then { g with revoked := true } else g, ?_, ?_⟩ hn
      · rw [hs.2]; exact List.mem_map_of_mem hg
      · split <;> rfl
    | reset c =>
      obtain ⟨g', hb', hr', -, -, hp⟩ := hs
      rcases List.mem_cons.mp (hp.subset hg) with rfl | hm
      · exact ⟨by rw [hb'], rfl, g, hg, rfl, hr'⟩
      · exact absurd ⟨g, hm, rfl⟩ hn

/-- The only call that marks a block as revoked is an accepted commit of its
revoke. -/
theorem revoked_by_revoke {r : Reserve} (h : r.Invariant) {b : Block} (hb : ¬ r.Revoked b)
    {req : Request} (hr : (r.exec req).1.Revoked b) :
    req = .commit (.revoke b) ∧ (r.exec req).2 = .done := by
  have same : (r.exec req).1.grants = r.grants → False := fun e => hb (by
    unfold Revoked at *; rwa [e] at hr)
  cases req with
  | ask needs =>
    refine (same ?_).elim
    simp only [exec]
    split
    · rename_i ha; exact (ask_spec h ha).2.2.1
    · rfl
  | next => exact (same (by simp only [exec]; split <;> rfl)).elim
  | giveBack c => exact (same (by simp only [exec]; split <;> rfl)).elim
  | abort step => exact (same rfl).elim
  | giveUp => exact (same (giveUp_same r).2.1).elim
  | tidy => exact (same (by simp only [exec]; split <;> rfl)).elim
  | commit step =>
    rcases hc : r.commit step with e | r'
    · exact (same (by simp [exec, hc])).elim
    have he : r.exec (.commit step) = (r', .done) := by simp [exec, hc]
    rw [he] at hr same ⊢
    obtain ⟨-, -, hs⟩ := commit_spec h hc
    obtain ⟨g, hg, hgb, hgr⟩ := hr
    cases step with
    | take c =>
      obtain ⟨n, rest, -, -, -, -, hg'⟩ := hs
      simp only [hg'] at hg
      rcases List.mem_cons.mp hg with rfl | hm
      · cases hgr
      · exact absurd ⟨g, hm, hgb, hgr⟩ hb
    | split c | merge c => exact (same hs.2).elim
    | revoke c =>
      rw [hs.2] at hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      by_cases hx : g'.block = c
      · rw [ite_eq_left hx] at hgb
        exact ⟨by rw [← hx, ← hgb], rfl⟩
      · rw [ite_eq_right hx] at hgb hgr
        exact absurd ⟨g', hg', hgb, hgr⟩ hb
    | reset c =>
      obtain ⟨g', -, -, -, -, hp⟩ := hs
      exact absurd ⟨g, hp.symm.subset (List.mem_cons_of_mem _ hg), hgb, hgr⟩ hb

end Reserve

theorem run_append (s : State) (a b : List (Nat × Request)) : run s (a ++ b) = run (run s a) b :=
  List.foldl_append ..

theorem exec_of_getElem? {s : State} {d : Nat} {r : Reserve} (h : s[d]? = some r)
    (req : Request) : (exec s d req).2 = (r.exec req).2 := by rw [exec_self h]

/-- A block that stops being held was reset, once it had been revoked. -/
theorem lost_in_run {d : Nat} {b : Block} : ∀ {reqs : List (Nat × Request)} {s : State},
    Invariant s → (∃ r, s[d]? = some r ∧ r.Holds b) →
    (¬ ∃ r, (run s reqs)[d]? = some r ∧ r.Holds b) →
    ∃ pre post, reqs = pre ++ (d, .commit (.reset b)) :: post ∧
      (exec (run s pre) d (.commit (.reset b))).2 = .done ∧
      ∃ r, (run s pre)[d]? = some r ∧ r.Revoked b := by
  intro reqs
  induction reqs with
  | nil => intro s _ hb hn; exact absurd hb hn
  | cons x reqs ih =>
    intro s h hb hn
    by_cases hx : ∃ r, (exec s x.1 x.2).1[d]? = some r ∧ r.Holds b
    · obtain ⟨pre, post, rfl, h2, h3⟩ := ih (exec_invariant h x.1 x.2).1 hx hn
      exact ⟨x :: pre, post, rfl, h2, h3⟩
    · obtain ⟨r, hr, hold⟩ := hb
      obtain ⟨e, req⟩ := x
      by_cases he : e = d
      · subst he
        have hi := h.each r (List.mem_of_getElem? hr)
        obtain ⟨rfl, h2, h3⟩ := Reserve.lost_by_reset hi hold (req := req) fun hh =>
          hx ⟨_, by rw [exec_getElem?_self, hr]; rfl, hh⟩
        exact ⟨[], reqs, rfl, (exec_of_getElem? hr _).trans h2, r, hr, h3⟩
      · exact absurd ⟨r, by rw [exec_getElem?_other s he]; exact hr, hold⟩ hx

/-- A block that becomes revoked had its revoke committed. -/
theorem revoked_in_run {d : Nat} {b : Block} : ∀ {reqs : List (Nat × Request)} {s : State},
    Invariant s → (¬ ∃ r, s[d]? = some r ∧ r.Revoked b) →
    (∃ r, (run s reqs)[d]? = some r ∧ r.Revoked b) →
    ∃ pre post, reqs = pre ++ (d, .commit (.revoke b)) :: post ∧
      (exec (run s pre) d (.commit (.revoke b))).2 = .done := by
  intro reqs
  induction reqs with
  | nil => intro s _ hn hb; exact absurd hb hn
  | cons x reqs ih =>
    intro s h hn hb
    by_cases hx : ∃ r, (exec s x.1 x.2).1[d]? = some r ∧ r.Revoked b
    · obtain ⟨r', hr', hrev⟩ := hx
      obtain ⟨e, req⟩ := x
      by_cases he : e = d
      · subst he
        rw [exec_getElem?_self] at hr'
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hr'
        have hi := h.each r (List.mem_of_getElem? hr)
        obtain ⟨rfl, h2⟩ := Reserve.revoked_by_revoke hi (fun hh => hn ⟨r, hr, hh⟩) hrev
        exact ⟨[], reqs, rfl, (exec_of_getElem? hr _).trans h2⟩
      · rw [exec_getElem?_other s he] at hr'
        exact absurd ⟨r', hr', hrev⟩ hn
    · obtain ⟨pre, post, rfl, h2⟩ := ih (exec_invariant h x.1 x.2).1 hx hb
      exact ⟨x :: pre, post, rfl, h2⟩

/-- What a take hands out shares no byte with a block that anybody holds. -/
theorem taken_apart {s : State} (h : Invariant s) {e : Nat} {c : Block}
    (ht : (exec s e (.commit (.take c))).2 = .done) {d : Nat} {r : Reserve}
    (hr : s[d]? = some r) {b : Block} (hb : r.Holds b) : c.Disjoint b := by
  rcases hq : s[e]? with _ | q
  · simp [exec, hq] at ht
  rw [exec_of_getElem? hq] at ht
  have hi := h.each q (List.mem_of_getElem? hq)
  obtain ⟨-, -, n, rest, hf, -⟩ := Reserve.commit_spec hi (Reserve.commit_done ht)
  obtain ⟨g, hg, rfl⟩ := hb
  by_cases hde : e = d
  · subst hde
    obtain rfl : q = r := by rw [hq] at hr; injection hr
    exact Cada.BlockTree.free_disjoint_live hi.tree hf
      (hi.live.symm.subset (List.mem_map_of_mem hg))
  · exact h.across hde hq hr (Cada.BlockTree.free_geometry hi.tree hf).2.1
      ((h.each r (List.mem_of_getElem? hr)).inside hg)

/-- **Memory is granted again only after its revoke and its reset.**  Take a block
that domain `d` holds, and any calls by any domains, after which some domain takes a
block that shares a byte with it.  Among those calls are an accepted commit of the
block's revoke and, after it, an accepted commit of its reset. -/
theorem regrant_after_reset {domains : List Allotment} {s₀ : State} (h : start domains = .ok s₀)
    (before : List (Nat × Request)) {d : Nat} {g : Grant} (hg : g ∈ held (run s₀ before) d)
    (hr : g.revoked = false) (reqs : List (Nat × Request)) {e : Nat} {c : Block}
    (ht : (exec (run (run s₀ before) reqs) e (.commit (.take c))).2 = .done)
    (hc : ¬ (c.offset + 2 ^ c.order ≤ g.block.offset ∨
      g.block.offset + 2 ^ g.block.order ≤ c.offset)) :
    let s := run s₀ before
    ∃ a b z, reqs = a ++ (d, .commit (.revoke g.block)) :: b ++
        (d, .commit (.reset g.block)) :: z ∧
      (exec (run s a) d (.commit (.revoke g.block))).2 = .done ∧
      (exec (run s (a ++ (d, .commit (.revoke g.block)) :: b)) d
        (.commit (.reset g.block))).2 = .done := by
  intro s
  have hs : Invariant s := (run_invariant (start_spec h).1 before).1
  obtain ⟨r, hd, hm⟩ := mem_held.mp hg
  have hi := hs.each r (List.mem_of_getElem? hd)
  obtain ⟨pre, z, rfl, h2, h3⟩ := lost_in_run (reqs := reqs) hs ⟨r, hd, g, hm, rfl⟩
    fun ⟨q, hq, hb⟩ => hc (taken_apart (run_invariant hs reqs).1 ht hq hb)
  obtain ⟨a, b, rfl, h4⟩ := revoked_in_run hs (fun ⟨q, hq, g', hg', hb, ht⟩ => by
    obtain rfl : q = r := by rw [hd] at hq; injection hq with hq; exact hq.symm
    rw [hi.unique hg' hm hb, hr] at ht
    cases ht) h3
  exact ⟨a, b, z, rfl, h4, h2⟩

/-! ## A demand is refused only when it has to be -/

/-- Cada's admission question answers exactly whether taking the demands largest first
succeeds. -/
theorem takeAll_iff_fits {s : Cada.BlockTree.State} (hs : s.Invariant)
    {ds : List Cada.BlockTree.Demand} (hsort : ds.Pairwise fun a b => b.order ≤ a.order) :
    (∃ x, Cada.BlockTree.takeAll s ds = .ok x) ↔ Cada.BlockTree.fits s ds = .ok () := by
  refine ⟨fun ⟨⟨placed, s'⟩, h⟩ => ?_, Cada.BlockTree.fits_takeAll hs hsort⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Cada.BlockTree.takeAll_ok hs h
  have hp := (h5.pairwise_iff fun h => Block.Disjoint.symm h).mp
    (Cada.BlockTree.live_pairwise h3)
  rw [List.pairwise_append] at hp
  refine (Cada.BlockTree.fits_ok_iff hs ds).mpr ⟨fun d hd => ?_, placed.map (·.2), ?_, hp.1, ?_⟩
  · rw [← h1] at hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact (h2 p hp).2
  · rw [← h1, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => (h2 p hp).1
  · intro b hb
    have hg := Cada.BlockTree.live_geometry h3 (h5.mem_iff.mpr (List.mem_append_left _ hb))
    rw [h4] at hg
    exact ⟨hg.1, hg.2.1, fun l hl => hp.2.2 b hb l hl⟩

namespace Reserve

theorem demands_perm (needs : List Need) :
    (demands (largestFirst needs)).Perm (demands needs) := (largestFirst_perm needs).map _

/-- `largestFirst` puts the largest first. -/
theorem largestFirst_sorted (needs : List Need) :
    (demands (largestFirst needs)).Pairwise fun a b => b.order ≤ a.order := by
    refine List.pairwise_map.mpr ?_
    refine (List.pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) needs).imp ?_
    · simp only [decide_eq_true_eq] at *; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    · exact fun h => by simpa using h

/-- The order of a demand does not matter to the splits it can need. -/
theorem splitsFor_largestFirst (tree : Cada.BlockTree.State) (needs : List Need) :
    splitsFor tree (demands (largestFirst needs)) = splitsFor tree (demands needs) := by
  unfold splitsFor; rw [Cada.BlockTree.splits_perm (demands_perm needs)]

/-- `ask` checks the memory, then the ids and then the slots. -/
theorem ask_ok_iff {r : Reserve} (hp : r.pending = []) (needs : List Need) :
    (∃ r', r.ask needs = .ok r') ↔
      (∃ x, Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) = .ok x) ∧
      total Need.ids needs + 2 * splitsFor r.tree (demands needs) ≤ r.ids ∧
      total Need.slots needs + 2 * splitsFor r.tree (demands needs) ≤ r.slots := by
  unfold ask
  simp only [splitsFor_largestFirst]
  rw [ite_eq_right (by simp [hp])]
  rcases ht : Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) with e | x
  · simp
  simp only
  split
  · simp; omega
  split
  · simp; omega
  · simp; omega

/-- **A demand is refused only when it has to be**, also when blocks are already
granted.  With nothing waiting, `ask` admits it exactly when its ids and slots are left,
with two of each for every split it can need, and some arrangement of its blocks is
free. -/
theorem ask_accepts_iff {r : Reserve} (h : r.Invariant) (hp : r.pending = [])
    (needs : List Need) : (∃ r', r.ask needs = .ok r') ↔
      total Need.ids needs + 2 * splitsFor r.tree (demands needs) ≤ r.ids ∧
      total Need.slots needs + 2 * splitsFor r.tree (demands needs) ≤ r.slots ∧
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b := by
  have hsort := largestFirst_sorted needs
  have hperm := demands_perm needs
  have key : (∃ x, Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) = .ok x) ↔
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b := by
    rw [takeAll_iff_fits h.tree hsort, Cada.BlockTree.fits_perm hperm,
      Cada.BlockTree.fits_ok_iff h.tree]
    simp [demands, List.map_map, Function.comp_def]
  rw [← key, ask_ok_iff hp]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩

/-- Once `tidy` has no merge to name, a demand is admitted exactly when splits alone can
serve it and its ids and slots are left with two of each for those splits and no more. -/
theorem ask_accepts_iff_tidy {r : Reserve} (h : r.Invariant) (hp : r.pending = [])
    (ht : r.tidy = .error .nothingToMerge) (needs : List Need) :
    (∃ r', r.ask needs = .ok r') ↔ ∃ n, Cada.BlockTree.splits r.tree (demands needs) = .ok n ∧
      total Need.ids needs + 2 * n ≤ r.ids ∧ total Need.slots needs + 2 * n ≤ r.slots := by
  have hm : Cada.BlockTree.nextMerge r.tree = none := by
    unfold tidy at ht
    rw [ite_eq_right (by simp [hp])] at ht
    split at ht
    · cases ht
    · assumption
  have hsort : (demands (largestFirst needs)).Pairwise fun a b => b.order ≤ a.order :=
    largestFirst_sorted needs
  rw [ask_ok_iff hp]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have := splitsFor_exact h.tree hm ((takeAll_iff_fits h.tree hsort).mp hx)
    rw [splitsFor_largestFirst, Cada.BlockTree.splits_perm (demands_perm needs)] at this
    exact ⟨_, this, h1, h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    have hs : splitsFor r.tree (demands needs) = n := by simp [splitsFor, hn]
    rw [← Cada.BlockTree.splits_perm (demands_perm needs)] at hn
    obtain ⟨placed, s', hx, -⟩ := Cada.BlockTree.splits_takeAll h.tree hn
    exact ⟨⟨_, hx⟩, by omega, by omega⟩

end Reserve

/-! ## Returning everything -/

namespace Reserve

/-- With nothing granted and nothing waiting, a demand is admitted exactly when its
ids and slots were allotted, beside those of the domain's blocks and of the blocks that
splits can add, no block is below the smallest, and for every order
the blocks of that order or more fit in the roots of that order or more. -/
theorem ask_accepts_iff_counted {r : Reserve} (h : r.Invariant) (hg : r.grants = [])
    (hp : r.pending = []) (needs : List Need) : (∃ r', r.ask needs = .ok r') ↔
      r.tree.blocks.length + total Need.ids needs + 2 * splitsFor r.tree (demands needs) ≤
        r.allotment.ids ∧
      r.tree.blocks.length + total Need.slots needs + 2 * splitsFor r.tree (demands needs) ≤
        r.allotment.slots ∧
      (∀ n ∈ needs, r.allotment.memory.minOrder ≤ n.order) ∧
      ∀ k, total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) ≤
        total (2 ^ ·.order) (r.allotment.memory.roots.filter (k ≤ ·.order)) := by
  have hids : r.tree.blocks.length + r.ids = r.allotment.ids := by
    simpa [hg, hp, total, h.none_aside hp] using h.ids
  have hslots : r.tree.blocks.length + r.slots = r.allotment.slots := by
    simpa [hg, hp, total, h.none_aside hp] using h.slots
  have hlive : r.tree.live = [] := by simpa [hg] using h.live
  have hmin : r.tree.minOrder = r.allotment.memory.minOrder :=
    congrArg Cada.BlockTree.Config.minOrder h.config
  have hperm := largestFirst_perm needs
  have hbytes : ∀ k, Cada.BlockTree.demandBytes k (demands (largestFirst needs)) =
      total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) := by
    intro k
    rw [← total_perm _ (hperm.filter _)]
    simp [Cada.BlockTree.demandBytes, demands, total, List.filter_map, Function.comp_def]
  have fits : (∃ x, Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) = .ok x) ↔
      (∀ n ∈ needs, r.allotment.memory.minOrder ≤ n.order) ∧
      ∀ k, total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) ≤
        total (2 ^ ·.order) (r.allotment.memory.roots.filter (k ≤ ·.order)) := by
    constructor
    · rintro ⟨⟨placed, t⟩, hx⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := Cada.BlockTree.takeAll_ok h.tree hx
      rw [hlive, List.append_nil] at h5
      refine ⟨fun n hn => ?_, fun k => ?_⟩
      · have : (⟨0, n.order⟩ : Cada.BlockTree.Demand) ∈ placed.map (·.1) := by
          rw [h1]; exact List.mem_map_of_mem (hperm.symm.subset hn)
        obtain ⟨p, hp, he⟩ := List.mem_map.mp this
        have := (h2 p hp).2
        rw [he, hmin] at this
        exact this
      · rw [← hbytes]
        refine Cada.BlockTree.fits_of_arrangement (h.config ▸ h.tree.1)
          (blocks := placed.map (·.2)) ?_ ?_ ?_ k
        · rw [← h1]; simpa using fun a b hab => (h2 _ hab).1
        · exact (h5.pairwise_iff Block.Disjoint.symm).mp (Cada.BlockTree.live_pairwise h3)
        · intro b hb
          have := (Cada.BlockTree.live_geometry h3 (h5.symm.subset hb)).2.1
          rwa [h4, h.config] at this
    · rintro ⟨h1, h2⟩
      refine Cada.BlockTree.takeAll_succeeds h.tree ?_ ?_ (by simp [hlive]) fun k => ?_
      · refine List.pairwise_map.mpr ?_
        have := List.pairwise_mergeSort (le := fun a b : Need => decide (b.order ≤ a.order))
          (by simp only [decide_eq_true_eq]; omega) (by simp; omega) needs
        simpa [largestFirst] using this
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        rw [hmin]; exact h1 n (hperm.subset hn)
      · rw [hlive, h.config, hbytes]
        exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (h2 k)
  rw [← fits, ask_ok_iff hp]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, a⟩
  · rintro ⟨b, c, a⟩; exact ⟨a, by omega, by omega⟩

/-- The calls that return every block a domain holds, each after the kernel has accepted
its step.  A block the kernel has revoked before is not revoked again. -/
def returns (r : Reserve) : List Request :=
  .giveUp :: r.grants.flatMap fun g => [.commit (.revoke g.block), .commit (.reset g.block)]

/-- The merges that `tidy` names, one after the other, at most `n` of them. -/
def merges : Nat → Reserve → List Request
  | 0, _ => []
  | n + 1, r => match r.tidy with
    | .ok step => .commit step :: merges n (r.exec (.commit step)).1
    | .error _ => []

/-- The calls that return everything a domain holds, and then join what was divided. -/
def returnAll (r : Reserve) : List Request :=
  let r' := r.returns.foldl (fun r req => (r.exec req).1) r
  r.returns ++ merges r'.tree.nodes r'

/-- The merges join everything that can be joined, and touch no grant. -/
theorem merges_spec : ∀ (n : Nat) {r : Reserve}, r.Invariant → r.pending = [] →
    r.tree.nodes ≤ n → let r' := (merges n r).foldl (fun r req => (r.exec req).1) r
    r'.Invariant ∧ r'.allotment = r.allotment ∧ r'.grants = r.grants ∧ r'.pending = [] ∧
      Cada.BlockTree.nextMerge r'.tree = none
  | 0, r, h, hp, hn => by
    refine ⟨h, rfl, rfl, hp, ?_⟩
    rcases hm : Cada.BlockTree.nextMerge r.tree with _ | b
    · exact hm
    · obtain ⟨_, -, -, -, -, h'⟩ := Cada.BlockTree.nextMerge_step h.tree hm
      omega
  | n + 1, r, h, hp, hn => by
    unfold merges
    rcases ht : r.tidy with e | step
    · refine ⟨h, rfl, rfl, hp, ?_⟩
      unfold tidy at ht
      rw [ite_eq_right (by simp [hp])] at ht
      split at ht
      · cases ht
      · assumption
    · obtain ⟨b, rfl⟩ := tidy_ok ht
      obtain ⟨r₁, h1, h2, h3, -, h4, h5, -, h6⟩ := join_spec h ht
      have he : (r.exec (.commit (.merge b))).1 = r₁ := by
        simp [exec, commit, plan, hp, ht, h1]
      simp only [List.foldl_cons, he]
      obtain ⟨g1, g2, g3, g4, g5⟩ := merges_spec n h2 h4 (by omega)
      exact ⟨g1, g2.trans h3, g3.trans h5, g4, g5⟩

theorem returnAll_empties : ∀ {bs : List Block} {r : Reserve}, r.Invariant → r.pending = [] →
    (r.grants.map (·.block)).Perm bs →
    let r' := (bs.flatMap fun b => [Request.commit (.revoke b), .commit (.reset b)]).foldl
      (fun r req => (r.exec req).1) r
    r'.Invariant ∧ r'.allotment = r.allotment ∧ r'.grants = [] ∧ r'.pending = []
  | [], r, h, hp, hb => ⟨h, rfl, by simpa using hb, hp⟩
  | b :: bs, r, h, hp, hb => by
    -- After the revoke, or its refusal because it was done before, the block is revoked.
    have h1 : ∃ r₁, (r.exec (.commit (.revoke b))).1 = r₁ ∧ r₁.Invariant ∧
        r₁.allotment = r.allotment ∧ r₁.pending = [] ∧ (r₁.grants.map (·.block)).Perm (b :: bs) ∧
        ∃ g, r₁.grant? b = some g ∧ g.revoked = true := by
      have hm : b ∈ r.grants.map (·.block) := hb.symm.subset (List.mem_cons_self ..)
      obtain ⟨g₀, hg₀, hgb₀⟩ := List.mem_map.mp hm
      obtain ⟨g, hg⟩ : ∃ g, r.grant? b = some g :=
        Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨g₀, hg₀, by simpa using hgb₀⟩)
      by_cases hr : g.revoked = true
      · refine ⟨r, ?_, h, rfl, hp, hb, g, hg, hr⟩
        simp [exec, commit, giveBack, hg, hr, hp]
      · have hr : g.revoked = false := by simpa using hr
        refine ⟨r.markRevoked b, ?_, markRevoked_spec h b, rfl, hp, ?_, ?_⟩
        · simp [exec, commit, giveBack, hg, hr]
        · have : (r.markRevoked b).grants.map (·.block) = r.grants.map (·.block) := by
            simp only [markRevoked, List.map_map]
            refine List.map_congr_left fun g _ => ?_
            simp only [Function.comp]
            split <;> rfl
          rw [this]; exact hb
        · obtain ⟨hgm, hgb⟩ := grant?_some hg
          obtain ⟨g', hg'⟩ : ∃ g', (r.markRevoked b).grant? b = some g' :=
            Option.isSome_iff_exists.mp (List.find?_isSome.mpr
              ⟨{ g with revoked := true }, List.mem_map.mpr ⟨g, hgm, by simp [hgb]⟩,
                by simpa using hgb⟩)
          refine ⟨g', hg', ?_⟩
          obtain ⟨hm', hb'⟩ := grant?_some hg'
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm'
          by_cases hx : x.block = b
          · rw [ite_eq_left hx]
          · rw [ite_eq_right hx] at hb'; exact absurd hb' hx
    obtain ⟨r₁, e₁, i₁, a₁, p₁, q₁, g, hg, hr⟩ := h1
    obtain ⟨r₂, e₂, i₂, a₂, p₂, q₂⟩ := recover_spec i₁ p₁ hg
    have h2 : (r₁.exec (.commit (.reset b))).1 = r₂ := by
      simp [exec, commit, giveBack, hg, hr, p₁, e₂]
    have hq : (r₂.grants.map (·.block)).Perm bs := by
      have := (q₂.map (·.block)).symm.trans q₁
      rw [List.map_cons, (grant?_some hg).2] at this
      exact this.cons_inv
    have ih := returnAll_empties i₂ p₂ hq
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, e₁, h2]
    exact ⟨ih.1, ih.2.1.trans (a₂.trans a₁), ih.2.2⟩

end Reserve

/-- **Returning everything restores the reserve.**  Once the kernel has accepted the
return of all that a domain holds, and the merges after it, the domain's reserve is the
one it started with: all its bytes, ids and slots are left again, and it is admitted
exactly the demands it was before anything was granted. -/
theorem returnAll_restores {domains : List Allotment} {s : State} (h : start domains = .ok s)
    (reqs : List (Nat × Request)) {d : Nat} {first r : Reserve} (hf : s[d]? = some first)
    (hr : (run s reqs)[d]? = some r) :
    (run s (reqs ++ r.returnAll.map (d, ·)))[d]? = some first := by
  obtain ⟨hs, -, hempty⟩ := start_spec h
  have hfm := List.mem_of_getElem? hf
  obtain ⟨fg, fp⟩ := hempty first hfm
  have fi := hs.each first hfm
  obtain ⟨hs', ha⟩ := run_invariant hs reqs
  have hi := hs'.each r (List.mem_of_getElem? hr)
  have hall : r.allotment = first.allotment := by
    have := congrArg (·[d]?) ha
    simpa [hr, hf] using this
  -- A run of one domain's calls is that run on its reserve.
  have single : ∀ (l : List Request) {t : State} {q : Reserve}, t[d]? = some q →
      (run t (l.map (d, ·)))[d]? = some (l.foldl (fun r req => (r.exec req).1) q) := by
    intro l
    induction l with
    | nil => intro t q hq; exact hq
    | cons x l ih => intro t q hq; exact ih (by rw [exec_getElem?_self, hq]; rfl)
  rw [run_append, single _ hr]
  congr 1
  obtain ⟨u1, u2, u3, u4⟩ := Reserve.giveUp_same r
  have hreturns : r.returns.foldl (fun r req => (r.exec req).1) r =
      ((r.grants.map (·.block)).flatMap fun b =>
        [Request.commit (.revoke b), .commit (.reset b)]).foldl
          (fun r req => (r.exec req).1) r.giveUp := by
    rw [List.flatMap_map]; rfl
  obtain ⟨i, a, g, p⟩ := Reserve.returnAll_empties (bs := r.grants.map (·.block))
    (Reserve.giveUp_spec hi) u3 (by rw [u2])
  rw [← hreturns] at i a g p
  unfold Reserve.returnAll
  simp only [List.foldl_append]
  generalize r.returns.foldl (fun r req => (r.exec req).1) r = q at i a g p ⊢
  obtain ⟨j, b, k, l, m⟩ := Reserve.merges_spec q.tree.nodes i p (Nat.le_refl _)
  generalize (Reserve.merges q.tree.nodes q).foldl (fun r req => (r.exec req).1) q = z at j b k l m ⊢
  have b : z.allotment = first.allotment := b.trans (a.trans (u4.trans hall))
  have k : z.grants = [] := k.trans g
  have htree : z.tree = first.tree := by
    have h1 := Cada.BlockTree.nextMerge_restores j.tree (by simpa [k] using j.live) m
    rw [j.config, b, started h first hfm] at h1
    injection h1 with h1; exact h1.symm
  have hz := j.none_aside l
  have hw := fi.none_aside fp
  have hids : z.ids = first.ids := by
    have h1 := j.ids; have h2 := fi.ids
    rw [k, l, b, hz, htree] at h1; rw [fg, fp, hw] at h2
    omega
  have hslots : z.slots = first.slots := by
    have h1 := j.slots; have h2 := fi.slots
    rw [k, l, b, hz, htree] at h1; rw [fg, fp, hw] at h2
    omega
  obtain ⟨⟩ := z
  obtain ⟨⟩ := first
  simp_all

end Odo.Spec.Grant
