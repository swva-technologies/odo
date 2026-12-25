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
* `returnAll_restores`: a domain that returns everything has all its bytes, ids and
  slots again, and is admitted exactly the demands it was when it started, however
  its memory has been divided meanwhile.
* `ask_accepts_iff`: whatever is granted, a demand is admitted exactly when its ids and
  its slots are left and some arrangement of its blocks is free, so it is refused only
  when it has to be.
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
  | giveUp => exact (same rfl).elim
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
  | giveUp => exact (same rfl).elim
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

/-- **A demand is refused only when it has to be**, also when blocks are already
granted.  With nothing waiting, `ask` admits it exactly when its ids and slots are left
and some arrangement of its blocks is free. -/
theorem ask_accepts_iff {r : Reserve} (h : r.Invariant) (hp : r.pending = [])
    (needs : List Need) : (∃ r', r.ask needs = .ok r') ↔
      total Need.ids needs ≤ r.ids ∧ total Need.slots needs ≤ r.slots ∧
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b := by
  have hsort : (demands (largestFirst needs)).Pairwise fun a b => b.order ≤ a.order := by
    refine List.pairwise_map.mpr ?_
    refine (List.pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) needs).imp ?_
    · simp only [decide_eq_true_eq] at *; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    · exact fun h => by simpa using h
  have hperm : (demands (largestFirst needs)).Perm (demands needs) :=
    (largestFirst_perm needs).map _
  have key : (∃ x, Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) = .ok x) ↔
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b := by
    rw [takeAll_iff_fits h.tree hsort, Cada.BlockTree.fits_perm hperm,
      Cada.BlockTree.fits_ok_iff h.tree]
    simp [demands, List.map_map, Function.comp_def]
  rw [← key]
  unfold ask
  rw [ite_eq_right (by simp [hp])]
  by_cases hi : r.ids < total Need.ids needs
  · simp [hi, Nat.not_le.mpr hi]
  by_cases hs : r.slots < total Need.slots needs
  · simp [hi, hs, Nat.not_le.mpr hs]
  rw [ite_eq_right hi, ite_eq_right hs]
  rcases ht : Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) with e | x
  · simp
  · simp [Nat.not_lt.mp hi, Nat.not_lt.mp hs]

end Reserve

/-! ## Returning everything -/

namespace Reserve

/-- With nothing granted and nothing waiting, a demand is admitted exactly when its
ids and slots were allotted, no block is below the smallest, and for every order
the blocks of that order or more fit in the roots of that order or more. -/
theorem ask_accepts_iff_counted {r : Reserve} (h : r.Invariant) (hg : r.grants = [])
    (hp : r.pending = []) (needs : List Need) : (∃ r', r.ask needs = .ok r') ↔
      total Need.ids needs ≤ r.allotment.ids ∧ total Need.slots needs ≤ r.allotment.slots ∧
      (∀ n ∈ needs, r.allotment.memory.minOrder ≤ n.order) ∧
      ∀ k, total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) ≤
        total (2 ^ ·.order) (r.allotment.memory.roots.filter (k ≤ ·.order)) := by
  have hids : r.ids = r.allotment.ids := by simpa [hg, hp, total] using h.ids
  have hslots : r.slots = r.allotment.slots := by simpa [hg, hp, total] using h.slots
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
  rw [← fits]
  unfold ask
  rw [ite_eq_right (by simp [hp])]
  by_cases h1 : r.ids < total Need.ids needs
  · rw [ite_eq_left h1]; simp; omega
  by_cases h2 : r.slots < total Need.slots needs
  · rw [ite_eq_right h1, ite_eq_left h2]; simp; omega
  rw [ite_eq_right h1, ite_eq_right h2]
  rcases hx : Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) with e | x
  · simp
  · simp only [Except.ok.injEq, exists_eq', true_iff, and_true]; omega

/-- The calls that return everything a domain holds, each after the kernel has
accepted its step.  A block the kernel has revoked before is not revoked again. -/
def returnAll (r : Reserve) : List Request :=
  .giveUp :: r.grants.flatMap fun g => [.commit (.revoke g.block), .commit (.reset g.block)]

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
return of all that a domain holds, all its bytes, ids and slots are left again, and
it is admitted exactly the demands it was before anything was granted. -/
theorem returnAll_restores {domains : List Allotment} {s : State} (h : start domains = .ok s)
    (reqs : List (Nat × Request)) {d : Nat} {first r : Reserve} (hf : s[d]? = some first)
    (hr : (run s reqs)[d]? = some r) : ∃ r',
    (run s (reqs ++ r.returnAll.map (d, ·)))[d]? = some r' ∧ r'.grants = [] ∧ r'.pending = [] ∧
      total (2 ^ ·.order) r'.tree.free = total (2 ^ ·.order) first.tree.free ∧
      r'.ids = first.ids ∧ r'.slots = first.slots ∧
      ∀ needs, (∃ x, r'.ask needs = .ok x) ↔ ∃ x, first.ask needs = .ok x := by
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
  obtain ⟨i, a, g, p⟩ := Reserve.returnAll_empties (bs := r.grants.map (·.block))
    (Reserve.giveUp_spec hi) rfl (.refl _)
  refine ⟨_, by rw [run_append]; exact single _ hr, ?_⟩
  have hform : r.returnAll.foldl (fun r req => (r.exec req).1) r =
      ((r.grants.map (·.block)).flatMap fun b =>
        [Request.commit (.revoke b), .commit (.reset b)]).foldl
          (fun r req => (r.exec req).1) r.giveUp := by
    rw [List.flatMap_map]; rfl
  rw [hform]
  revert i a g p
  generalize ((r.grants.map (·.block)).flatMap fun b =>
    [Request.commit (.revoke b), .commit (.reset b)]).foldl
      (fun r req => (r.exec req).1) r.giveUp = r'
  intro i a g p
  have a : r'.allotment = first.allotment := a.trans hall
  have free : ∀ {q : Reserve}, q.Invariant → q.grants = [] →
      total (2 ^ ·.order) q.tree.free = total (2 ^ ·.order) q.allotment.memory.roots := by
    intro q hq hg
    have hl : q.tree.live = [] := by simpa [hg] using hq.live
    have := Cada.BlockTree.bytes_conserved hq.tree
    rw [hl, hq.config] at this
    simp only [Cada.bytes, List.map_nil, List.sum_nil, Nat.zero_add] at this
    exact this
  refine ⟨g, p, ?_, ?_, ?_, fun needs => ?_⟩
  · rw [free i g, free fi fg, a]
  · have h1 := i.ids; have h2 := fi.ids
    rw [g, p, a] at h1; rw [fg, fp] at h2
    omega
  · have h1 := i.slots; have h2 := fi.slots
    rw [g, p, a] at h1; rw [fg, fp] at h2
    omega
  · rw [Reserve.ask_accepts_iff_counted i g p, Reserve.ask_accepts_iff_counted fi fg fp, a]

end Odo.Spec.Grant
