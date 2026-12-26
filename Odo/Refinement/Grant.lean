-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Cada.Refinement.Division
import Odo.Spec.GrantSafety

/-!
# Grants on the block tree that runs

`Odo.Spec.Grant` keeps a domain's memory in the specification of Cada's block tree.
`tree_runs` says that Cada's compiled tree can hold the same memory: started on a
domain's allotment, some sequence of its calls leaves it in the state the domain's
reserve is in, whatever calls the domains have made.

`splitsFor_runs` says that `ask`'s count of splits is what Cada's compiled `splits`,
`divided` and `most_divided` answer.

Every step is one call, `cada_tree_commit`, and Cada's `run_eq` says what a sequence
of them does.
-/

namespace Odo.Refinement.Grant

open Odo.Spec.Grant
open Cada (Block)
open Cada.Core.BlockTree (Call Roots configIn)

/-- What a sequence of the compiled tree's calls does to a state. -/
noncomputable def follow (tree : Cada.BlockTree.State) (calls : List Call) :
    Cada.BlockTree.State :=
  calls.foldl (fun s c => (Cada.BlockTree.exec s c.request).1) tree

/-- A call changes a reserve's tree by one commit, if at all. -/
theorem exec_tree (r : Reserve) (req : Request) : (r.exec req).1.tree = r.tree ∨
    ∃ step, Cada.BlockTree.commit r.tree step = .ok (r.exec req).1.tree := by
  have adv : ∀ {step r'}, r.advance step = .ok r' →
      Cada.BlockTree.commit r.tree step = .ok r'.tree := by
    intro step r' h
    unfold Reserve.advance at h
    split at h
    · cases h
    · cases h
    · rename_i ht
      rw [ht]
      split at h <;> cases h
      · rw [(Reserve.settle_same _).1]
      · rfl
      · rfl
  cases req with
  | ask needs =>
    left; simp only [Reserve.exec]; split
    · rename_i h
      unfold Reserve.ask at h
      simp only at h
      repeat' split at h
      all_goals cases h
      rfl
    · rfl
  | next => left; simp only [Reserve.exec]; split <;> rfl
  | giveBack b => left; simp only [Reserve.exec]; split <;> rfl
  | abort step => exact .inl rfl
  | giveUp => exact .inl (Reserve.giveUp_same r).1
  | tidy => left; simp only [Reserve.exec]; split <;> rfl
  | commit step =>
    rcases hc : r.commit step with e | r'
    · left; simp [Reserve.exec, hc]
    simp only [Reserve.exec, hc]
    cases step with
    | revoke b =>
      left
      simp only [Reserve.commit] at hc
      repeat' split at hc
      all_goals cases hc
      rfl
    | reset b =>
      right
      simp only [Reserve.commit] at hc
      repeat' split at hc
      all_goals try cases hc
      unfold Reserve.recover at hc
      split at hc
      · cases hc
      · rename_i ht; cases hc; exact ⟨_, ht⟩
    | _ =>
      right
      rcases Reserve.commit_cases (by simp) (by simp) hc with ⟨s, -, -, h⟩ | ⟨b, -, -, h⟩
      · exact ⟨s, adv h⟩
      · unfold Reserve.join at h
        split at h
        · cases h
        · rename_i ht; cases h; exact ⟨_, ht⟩

/-- Every accepted commit is a call of the compiled tree: its block's offset and
order fit in words. -/
theorem commit_is_call {s t : Cada.BlockTree.State} (hs : s.Invariant)
    {step : Cada.BlockTree.Step} (h : Cada.BlockTree.commit s step = .ok t) :
    ∃ c : Call, (Cada.BlockTree.exec s c.request).1 = t := by
  have fits : ∀ {b : Block}, (∃ r ∈ s.config.roots, b.Inside r) → b.offset + 2 ^ b.order ≤ 2 ^ 64 :=
    fun ⟨r, hr, hb⟩ => Nat.le_trans hb.2 (hs.1.1 r hr).2.2
  have word : ∀ {b : Block} {kind : UInt64}, b.offset + 2 ^ b.order ≤ 2 ^ 64 →
      Cada.Core.BlockTree.stepOf kind b = step → ∃ c : Call,
        (Cada.BlockTree.exec s c.request).1 = t := by
    intro b kind hb hk
    have h1 : b.offset < 2 ^ 64 := by have := Nat.two_pow_pos b.order; omega
    have h2 : b.order < 2 ^ 64 := by
      have := Nat.lt_two_pow_self (n := b.order); omega
    refine ⟨.commit kind (.ofNat b.offset) (.ofNat b.order), ?_⟩
    simp only [Call.request, UInt64.toNat_ofNat_of_lt' h1, UInt64.toNat_ofNat_of_lt' h2, hk,
      Cada.BlockTree.exec, h]
  have hc := (Cada.BlockTree.commit_spec hs h).2.2
  cases step with
  | take b =>
    exact word (kind := 0) (fits (Cada.BlockTree.free_geometry hs
      (hc.2.symm.subset (List.mem_cons_self ..))).2.1) (by simp [Cada.Core.BlockTree.stepOf])
  | split b =>
    obtain ⟨-, -, rest, hp, -⟩ := hc
    exact word (kind := 1) (fits (Cada.BlockTree.free_geometry hs
      (hp.symm.subset (List.mem_cons_self ..))).2.1) (by simp [Cada.Core.BlockTree.stepOf])
  | merge b =>
    obtain ⟨hlt, -, rest, hp, -⟩ := hc
    have hu := fits (Cada.BlockTree.free_geometry hs (b := b.upper)
      (hp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.1
    refine word (b := b) (kind := 2) ?_ (by simp [Cada.Core.BlockTree.stepOf])
    have : 2 ^ b.order = 2 ^ (b.order - 1) + 2 ^ (b.order - 1) := by
      rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
    simp only [Block.upper] at hu
    omega
  | release b =>
    exact word (kind := 3) (fits (Cada.BlockTree.live_geometry hs
      (hc.1.symm.subset (List.mem_cons_self ..))).2.1) (by simp [Cada.Core.BlockTree.stepOf])

/-- **The tree that runs can hold every domain's memory.**  Start Cada's compiled
block tree on what domain `d` was allotted.  After any calls by any domains, some
calls of the compiled tree bring it to the state of `d`'s reserve. -/
theorem tree_runs {domains : List Allotment} {s : State} (h : start domains = .ok s)
    (reqs : List (Nat × Request)) {d : Nat} {r : Reserve} (hr : (run s reqs)[d]? = some r)
    {smallest count words : UInt64} (memory : Roots words)
    (hstart : (Cada.Core.BlockTree.start smallest count words memory).read 0 = 0)
    (hconfig : configIn memory.mem smallest count = r.allotment.memory) :
    ∃ (p : Cada.Core.BlockTree.BlockTree) (calls : List Call),
      p.mem = Cada.Core.BlockTree.start smallest count words memory ∧
      (calls.foldl Call.run p).state = r.tree := by
  obtain ⟨p, hp, hs⟩ := (Cada.Core.BlockTree.start_eq smallest count words memory).2 hstart
  have key : ∀ (reqs : List (Nat × Request)) {s : State} {q : Reserve}, Invariant s →
      s[d]? = some q → (run s reqs)[d]? = some r → ∃ calls, follow q.tree calls = r.tree := by
    intro reqs
    induction reqs with
    | nil => intro s q _ hq hr; rw [show run s [] = s from rfl, hq] at hr; cases hr; exact ⟨[], rfl⟩
    | cons x reqs ih =>
      intro s q hi hq hr
      obtain ⟨e, req⟩ := x
      have hi' := (exec_invariant hi e req).1
      by_cases he : e = d
      · subst he
        obtain ⟨calls, hc⟩ := ih hi' (q := (q.exec req).1) (by rw [exec_getElem?_self, hq]; rfl) hr
        rcases exec_tree q req with ht | ⟨step, ht⟩
        · exact ⟨calls, ht ▸ hc⟩
        · obtain ⟨c, hcall⟩ := commit_is_call (hi.each q (List.mem_of_getElem? hq)).tree ht
          exact ⟨c :: calls, by simp only [follow, List.foldl_cons, hcall]; exact hc⟩
      · exact ih hi' (by rw [exec_getElem?_other s he]; exact hq) hr
  obtain ⟨h1, h2, -⟩ := start_spec h
  have hlen : d < s.length := by
    have := congrArg List.length (run_invariant h1 reqs).2
    simp only [List.length_map] at this
    exact this ▸ (List.getElem?_eq_some_iff.mp hr).1
  have hq : s[d]? = some s[d] := List.getElem?_eq_getElem hlen
  have ha : s[d].allotment = r.allotment := by
    have := congrArg (·[d]?) (run_invariant h1 reqs).2
    simpa [hr, hq] using this.symm
  have hfirst : Cada.BlockTree.start s[d].allotment.memory = .ok s[d].tree :=
    started h _ (List.mem_of_getElem? hq)
  obtain ⟨calls, hc⟩ := key reqs h1 hq hr
  refine ⟨p, calls, hp, ?_⟩
  have hpt : p.state = s[d].tree := by
    rw [hconfig, ← ha, hfirst] at hs; injection hs with hs; exact hs.symm
  rw [Cada.Core.BlockTree.run_eq, hpt]
  exact hc

/-- **The count of splits that runs is the one that `ask` makes.**  Give Cada's compiled
`splits` how many blocks are wanted of each order.  Its answer is `splitsFor`'s, or it is
a refusal, and then `splitsFor` is what is left of the most that can be divided, which the
compiled `most_divided` and `divided` give. -/
theorem splitsFor_runs (p : Cada.Core.BlockTree.BlockTree) (wanted : Cada.Core.BlockTree.Wanted)
    {ds : List Cada.BlockTree.Demand} (h : Cada.Core.BlockTree.Tallies wanted ds) :
    splitsFor p.state ds =
      if (Cada.Core.BlockTree.splitsAll p wanted).toNat < 2 ^ 63 then
        (Cada.Core.BlockTree.splitsAll p wanted).toNat
      else (Cada.Core.BlockTree.mostDividedAll p).toNat -
        (Cada.Core.BlockTree.dividedAll p).toNat := by
  unfold splitsFor
  rw [Cada.Core.BlockTree.splits_eq p wanted h, Cada.Core.BlockTree.divided_eq,
    Cada.Core.BlockTree.mostDivided_eq, Cada.Core.BlockTree.splitsReply]
  by_cases hw : (Cada.Core.BlockTree.splitsAll p wanted).toNat < 2 ^ 63
  · simp only [ite_eq_left hw]
  · simp only [ite_eq_right hw]

end Odo.Refinement.Grant
