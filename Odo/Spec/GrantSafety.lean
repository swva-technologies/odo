-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Grant

/-!
# Grants: what holds after any calls

`Reserve.exec_invariant` keeps each reserve's invariant through every call, valid
or not.  From it, for every state that can be reached:

* `grants_disjoint`: no two granted blocks share a byte, whoever holds them;
* `reserve_conserved`: bytes, ids and slots are neither lost nor made, and each block,
  divided or not, has an id and a slot;
* `grantResult_local`: what a call does and answers depends on its own domain's
  reserve, and `run_local`: so does a whole history;
* `abort_unchanged`, `refused_unchanged`: a step the kernel refused, and a call
  that is refused, change nothing;
* `admitted_step`, `admitted_finishes`: an admitted demand is never refused later;
* `split_has_room`: nor does the kernel run out of ids or slots while it divides blocks.

That blocks are disjoint, and that bytes are conserved, are Cada's theorems about
its block tree, applied here.
-/

namespace Odo.Spec.Grant

open Cada (Block)

/-! ## Lists -/

theorem total_cons {α : Type} (f : α → Nat) (a : α) (l : List α) :
    total f (a :: l) = f a + total f l := by simp [total]

theorem total_perm {α : Type} (f : α → Nat) {l l' : List α} (h : l.Perm l') :
    total f l = total f l' := (h.map f).sum_nat

/-- Taking the element that `find?` finds out of a list leaves the others. -/
theorem perm_eraseP {α : Type} {p : α → Bool} : ∀ {l : List α} {a : α}, l.find? p = some a →
    l.Perm (a :: l.eraseP p)
  | [], _, h => by simp at h
  | x :: l, a, h => by
    rw [List.find?_cons] at h
    cases hp : p x with
    | true => simp only [hp, Option.some.injEq] at h; subst h; simp [hp]
    | false =>
      simp only [hp] at h
      rw [List.eraseP_cons_of_neg (by simp [hp])]
      exact ((perm_eraseP h).cons x).trans (List.Perm.swap ..)

theorem largestFirst_perm (needs : List Need) : (largestFirst needs).Perm needs :=
  List.mergeSort_perm ..

/-! ## The block tree's plan -/

open Cada.BlockTree in
/-- Enough steps for a `drive` to finish are enough when there are more. -/
theorem drive_more {κ : Type} (call : κ → Cada.BlockTree.Step → κ × Bool) (k : Nat) :
    ∀ {n m : Nat} {x : κ} {s : Cada.BlockTree.State}, n ≤ m →
      (drive call k n x s).result ≠ .error .unfinished →
      drive call k m x s = drive call k n x s := by
  intro n
  induction n with
  | zero => intro m x s _ h; exact absurd rfl h
  | succ n ih =>
    intro m x s hm h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold drive at h ⊢
    rcases hp : plan s k with e | step
    · rfl
    simp only [hp] at h ⊢
    rcases hc : call x step with ⟨x', _ | _⟩
    · rfl
    simp only [hc] at h ⊢
    rcases ht : commit s step with e | s'
    · rfl
    simp only [ht] at h ⊢
    cases step <;> first
      | rfl
      | (simp only at h ⊢; rw [ih (by omega) h])

open Cada.BlockTree in
/-- One planned step brings `take` nearer to the block it was going to take. -/
theorem take_after {s s' : Cada.BlockTree.State} (hs : s.Invariant) {k : Nat}
    {step : Cada.BlockTree.Step} (hp : Cada.BlockTree.plan s k = .ok step)
    (hc : Cada.BlockTree.commit s step = .ok s') :
    match step with
    | .take b => Cada.BlockTree.take s k = .ok (b, s')
    | _ => Cada.BlockTree.take s' k = Cada.BlockTree.take s k := by
  have hcfg := (commit_spec hs hc).2.1
  have fin := (drive_finishes (fun _ _ => ((), true)) () hs k).2.1
  obtain ⟨f, hf⟩ : ∃ f, s.config.stepBound k = f + 1 := ⟨_, rfl⟩
  have key : drive (fun _ _ => ((), true)) k (f + 1) () s = match step with
      | .take b => ⟨s', (), [step], .ok b⟩
      | _ => let d := drive (fun _ _ => ((), true)) k f () s'
             { d with trace := step :: d.trace } := by
    rw [drive]; simp only [hp, hc]; cases step <;> rfl
  unfold take
  rw [hcfg, hf, key]
  rw [hf, key] at fin
  cases step <;> simp only at fin ⊢
  all_goals rw [drive_more _ k (Nat.le_succ f) fin]

/-! ## The splits set aside -/

/-- What `splitsFor` answers is the exact number of splits, or all that the tree has
room for. -/
theorem splitsFor_spec {tree : Cada.BlockTree.State} (h : tree.Invariant)
    (ds : List Cada.BlockTree.Demand) :
    Cada.BlockTree.splits tree ds = .ok (splitsFor tree ds) ∨
      splitsFor tree ds + tree.nodes = tree.config.maxNodes := by
  unfold splitsFor
  rcases Cada.BlockTree.splits tree ds with e | n
  · right; have := Cada.BlockTree.nodes_le h; simp only; omega
  · exact .inl rfl

/-- When no merge is left to make, an admitted demand has its exact number. -/
theorem splitsFor_exact {tree : Cada.BlockTree.State} (h : tree.Invariant)
    (hm : Cada.BlockTree.nextMerge tree = none) {ds : List Cada.BlockTree.Demand}
    (hf : Cada.BlockTree.fits tree ds = .ok ()) :
    Cada.BlockTree.splits tree ds = .ok (splitsFor tree ds) := by
  obtain ⟨n, hn⟩ := Cada.BlockTree.splits_of_merged h hm hf
  simp [splitsFor, hn]

/-! ## One call -/

namespace Reserve

/-- Settling changes neither the memory nor the grants nor what is waiting. -/
theorem settle_same (r : Reserve) : r.settle.tree = r.tree ∧ r.settle.grants = r.grants ∧
    r.settle.pending = r.pending ∧ r.settle.allotment = r.allotment := by
  unfold settle; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- With nothing waiting, nothing is set aside for splits. -/
theorem Invariant.none_aside {r : Reserve} (h : r.Invariant) (hp : r.pending = []) :
    r.splits = 0 := by
  rcases h.enough with h' | ⟨h', -⟩
  · rw [hp, show demands [] = [] from rfl, Cada.BlockTree.splits_nil h.tree] at h'
    injection h' with h'; exact h'.symm
  · exact absurd hp h'

/-- Settling gives a reserve its invariant when only the count of splits was too large
for a demand that has ended. -/
theorem settle_spec {r : Reserve} (tree : r.tree.Invariant)
    (config : r.tree.config = r.allotment.memory)
    (live : r.tree.live.Perm (r.grants.map (·.block)))
    (ids : r.tree.blocks.length + total Grant.ids r.grants + total Need.ids r.pending +
      2 * r.splits + r.ids = r.allotment.ids)
    (slots : r.tree.blocks.length + total Grant.slots r.grants + total Need.slots r.pending +
      2 * r.splits + r.slots = r.allotment.slots)
    (enough : Cada.BlockTree.splits r.tree (demands r.pending) = .ok r.splits ∨
      r.splits + r.tree.nodes = r.tree.config.maxNodes)
    (fits : ∃ x, Cada.BlockTree.takeAll r.tree (demands r.pending) = .ok x) :
    r.settle.Invariant := by
  unfold settle
  split
  · rename_i hp
    refine ⟨tree, config, live, ?_, ?_, .inl ?_, fits⟩
    · simp only; omega
    · simp only; omega
    · simp only [hp]; exact Cada.BlockTree.splits_nil tree
  · rename_i hp
    exact ⟨tree, config, live, ids, slots, enough.imp_right fun h => ⟨hp, h⟩, fits⟩

/-- What the demand still asks for has memory, so its next step is planned and
the block tree accepts it. -/
theorem Invariant.plans {r : Reserve} (h : r.Invariant) {n : Need} {rest : List Need}
    (hp : r.pending = n :: rest) : ∃ step tree, Cada.BlockTree.plan r.tree n.order = .ok step ∧
      Cada.BlockTree.commit r.tree step = .ok tree ∧
      ((∃ b, step = .take b ∧ b.order = n.order) ∨
        (tree.live = r.tree.live ∧ tree.distance n.order < r.tree.distance n.order ∧
          ∀ b, step ≠ .take b)) := by
  obtain ⟨x, hx⟩ := h.fits
  rcases hs : Cada.BlockTree.plan r.tree n.order with e | step
  · exfalso
    rcases ht : Cada.BlockTree.take r.tree n.order with e' | ⟨b, s'⟩
    · simp [demands, hp, Cada.BlockTree.takeAll, ht] at hx
    · obtain ⟨hk, b, hb⟩ := (Cada.BlockTree.take_ok_iff h.tree n.order).mp ⟨b, s', ht⟩
      rcases (Cada.BlockTree.plan_refuses_iff h.tree _ e).mp hs with ⟨h', -⟩ | ⟨-, h', -⟩
      · omega
      · exact h' ⟨b, hb⟩
  · obtain ⟨tree, h1, h2⟩ := Cada.BlockTree.plan_progress h.tree hs
    exact ⟨step, tree, rfl, h1, h2⟩

theorem plan_ok {r : Reserve} {step : Cada.BlockTree.Step} (h : r.plan = .ok step) :
    ∃ n rest, r.pending = n :: rest ∧ Cada.BlockTree.plan r.tree n.order = .ok step := by
  unfold plan at h
  split at h
  · cases h
  · rename_i n rest hp
    refine ⟨n, rest, hp, ?_⟩
    split at h
    · rename_i hs; cases h; exact hs
    · cases h

/-- What a planned step does. -/
theorem advance_spec {r r' : Reserve} (h : r.Invariant) {step : Cada.BlockTree.Step}
    (hp : r.plan = .ok step) (ha : r.advance step = .ok r') :
    r'.Invariant ∧ r'.allotment = r.allotment ∧
      Cada.BlockTree.commit r.tree step = .ok r'.tree ∧
      ((∃ b n rest, step = .take b ∧ b ∈ r.tree.free ∧ r.pending = n :: rest ∧
          b.order = n.order ∧ r'.pending = rest ∧
          r'.grants = ⟨b, n.ids, n.slots, false⟩ :: r.grants) ∨
        (r'.pending = r.pending ∧ r'.grants = r.grants ∧ ∀ b, step ≠ .take b)) := by
  obtain ⟨n, rest, hn, hs⟩ := plan_ok hp
  obtain ⟨step', tree, hs', hc, hstep⟩ := h.plans hn
  obtain rfl : step = step' := by rw [hs] at hs'; injection hs'
  have hspec := Cada.BlockTree.commit_spec h.tree hc
  have hafter := take_after h.tree hs hc
  obtain ⟨x, hx⟩ := h.fits
  have hcount : tree.blocks.length = 2 * tree.nodes + r.tree.roots.length := by
    rw [Cada.BlockTree.blocks_length, Cada.BlockTree.roots_length hspec.2.1]
  have hbefore := Cada.BlockTree.blocks_length r.tree
  have hnodes := Cada.BlockTree.commit_nodes h.tree hc
  have hmost := Cada.BlockTree.nodes_le hspec.1
  rw [hspec.2.1] at hmost
  have hids := h.ids
  have hslots := h.slots
  -- What the step leaves to split, when the count was exact.
  have hleft : Cada.BlockTree.splits r.tree (demands r.pending) = .ok r.splits →
      (∃ b, step = .take b ∧ Cada.BlockTree.splits tree (demands rest) = .ok r.splits) ∨
      ∃ b m, step = .split b ∧ r.splits = m + 1 ∧
        Cada.BlockTree.splits tree (demands r.pending) = .ok m := by
    intro he
    rw [hn] at he
    rcases Cada.BlockTree.splits_step h.tree he with ⟨b, t, h1, h2, -, h3⟩ | ⟨b, t, m, h1, h2, h3, h4⟩
    · obtain rfl : step = .take b := by simp only [hs] at h1; injection h1
      rw [hc] at h2; cases h2
      exact .inl ⟨b, rfl, h3⟩
    · obtain rfl : step = .split b := by simp only [hs] at h1; injection h1
      rw [hc] at h2; cases h2
      exact .inr ⟨b, m, rfl, h3, hn ▸ h4⟩
  unfold advance at ha
  rw [hn, hc] at ha
  rcases hstep with ⟨b, rfl, ho⟩ | ⟨hl, -, ht⟩
  · simp only [Except.ok.injEq] at ha
    subst ha
    obtain ⟨e1, e2, e3, e4⟩ := settle_same { r with
      tree, pending := rest, grants := ⟨b, n.ids, n.slots, false⟩ :: r.grants }
    simp only at hnodes
    simp only [hn, total_cons] at hids hslots
    refine ⟨settle_spec hspec.1 (hspec.2.1.trans h.config) (hspec.2.2.1.trans (h.live.cons b))
      ?_ ?_ ?_ ?_, e4, by rw [e1]; exact hc, .inl ⟨b, n, rest, rfl, ?_, hn, ho, e3, e2⟩⟩
    · simp only [total_cons]; omega
    · simp only [total_cons]; omega
    · rcases h.enough with he | ⟨-, he⟩
      · rcases hleft he with ⟨_, -, h'⟩ | ⟨_, _, h', -⟩
        · exact .inl h'
        · cases h'
      · right; simp only; rw [hspec.2.1]; omega
    · simp only at hafter
      simp only [demands, hn, List.map_cons, Cada.BlockTree.takeAll, hafter] at hx
      show ∃ x, Cada.BlockTree.takeAll tree (demands rest) = .ok x
      rcases hr : Cada.BlockTree.takeAll tree (demands rest) with e | y
      · simp only [demands] at hr; rw [hr] at hx; cases hx
      · exact ⟨y, rfl⟩
    · exact (Cada.BlockTree.take_step_accepts_iff h.tree b).mp ⟨tree, hc⟩
  · have hsame : Cada.BlockTree.take tree n.order = Cada.BlockTree.take r.tree n.order := by
      cases step with
      | take b => exact absurd rfl (ht b)
      | _ => exact hafter
    have hfits : ∃ x, Cada.BlockTree.takeAll tree (demands r.pending) = .ok x := by
      refine ⟨x, ?_⟩
      simp only [demands, hn, List.map_cons, Cada.BlockTree.takeAll, hsame] at hx ⊢
      exact hx
    have hne : r.pending ≠ [] := by simp [hn]
    cases step with
    | take b => exact absurd rfl (ht b)
    | release b => cases ha
    | split b =>
      simp only [Except.ok.injEq] at ha
      rw [← hn] at ha
      subst ha
      simp only at hnodes
      have hone : 1 ≤ r.splits := by
        rcases h.enough with he | ⟨-, he⟩
        · rcases hleft he with ⟨_, h', -⟩ | ⟨_, m, -, h', -⟩
          · cases h'
          · omega
        · omega
      refine ⟨⟨hspec.1, hspec.2.1.trans h.config, hl ▸ h.live, ?_, ?_, ?_, hfits⟩, rfl, hc,
        .inr ⟨rfl, rfl, ht⟩⟩
      · simp only; omega
      · simp only; omega
      · rcases h.enough with he | ⟨-, he⟩
        · rcases hleft he with ⟨_, h', -⟩ | ⟨_, m, -, h', h''⟩
          · cases h'
          · left; simp only [h', Nat.add_sub_cancel]; exact h''
        · right; refine ⟨hne, ?_⟩; simp only; rw [hspec.2.1]; omega
    | merge b =>
      simp only [Except.ok.injEq] at ha
      rw [← hn] at ha
      subst ha
      simp only at hnodes
      refine ⟨⟨hspec.1, hspec.2.1.trans h.config, hl ▸ h.live, ?_, ?_, ?_, hfits⟩, rfl, hc,
        .inr ⟨rfl, rfl, ht⟩⟩
      · simp only; omega
      · simp only; omega
      · rcases h.enough with he | ⟨-, he⟩
        · rcases hleft he with ⟨_, h', -⟩ | ⟨_, m, h', -⟩ <;> cases h'
        · right; refine ⟨hne, ?_⟩; simp only; rw [hspec.2.1]; omega

/-- The merge that `tidy` names can be made: it ends two objects and touches no grant. -/
theorem join_spec {r : Reserve} (h : r.Invariant) {b : Block} (ht : r.tidy = .ok (.merge b)) :
    ∃ r', r.join b = .ok r' ∧ r'.Invariant ∧ r'.allotment = r.allotment ∧ r.pending = [] ∧
      r'.pending = [] ∧ r'.grants = r.grants ∧
      Cada.BlockTree.commit r.tree (.merge b) = .ok r'.tree ∧
      r'.tree.nodes + 1 = r.tree.nodes := by
  unfold tidy at ht
  split at ht; · cases ht
  rename_i hp
  have hp : r.pending = [] := by simpa using hp
  split at ht <;> cases ht
  rename_i hm
  obtain ⟨tree, hc, hi, hcfg, hl, hn⟩ := Cada.BlockTree.nextMerge_step h.tree hm
  have hcount : tree.blocks.length = 2 * tree.nodes + r.tree.roots.length := by
    rw [Cada.BlockTree.blocks_length, Cada.BlockTree.roots_length hcfg]
  have hbefore := Cada.BlockTree.blocks_length r.tree
  have hids := h.ids
  have hslots := h.slots
  have h0 := h.none_aside hp
  refine ⟨{ r with tree, ids := r.ids + 2, slots := r.slots + 2 }, by unfold join; rw [hc],
    ⟨hi, hcfg.trans h.config, hl ▸ h.live, ?_, ?_, .inl ?_, ?_⟩,
    rfl, hp, hp, rfl, hc, hn⟩
  · simp only; omega
  · simp only; omega
  · simp only [hp, h0]; exact Cada.BlockTree.splits_nil hi
  · simp [hp, demands, Cada.BlockTree.takeAll]

theorem tidy_ok {r : Reserve} {step : Step} (h : r.tidy = .ok step) : ∃ b, step = .merge b := by
  unfold tidy at h
  repeat' split at h
  all_goals cases h
  exact ⟨_, rfl⟩

theorem grant?_some {r : Reserve} {b : Block} {g : Grant} (h : r.grant? b = some g) :
    g ∈ r.grants ∧ g.block = b :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem giveBack_ok {r : Reserve} {b : Block} {step : Step} (h : r.giveBack b = .ok step) :
    ∃ g, r.grant? b = some g ∧ ((g.revoked = false ∧ step = .revoke b) ∨
      (g.revoked = true ∧ r.pending = [] ∧ step = .reset b)) := by
  unfold giveBack at h
  split at h
  · cases h
  · rename_i g hg
    refine ⟨g, hg, ?_⟩
    split at h
    · rename_i hr; cases h; exact .inl ⟨hr, rfl⟩
    · rename_i hr
      split at h
      · cases h
      · rename_i hp
        cases h
        exact .inr ⟨by simpa using hr, by simpa using hp, rfl⟩

theorem total_mark (f : Grant → Nat) (b : Block) (hf : ∀ g v, f { g with revoked := v } = f g)
    (l : List Grant) :
    total f (l.map fun g => if g.block = b then { g with revoked := true } else g) =
      total f l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, total_cons, total_cons, ih]
    split
    · rw [hf]
    · rfl

theorem markRevoked_spec {r : Reserve} (h : r.Invariant) (b : Block) :
    (r.markRevoked b).Invariant := by
  have hb : (r.markRevoked b).grants.map (·.block) = r.grants.map (·.block) := by
    simp only [markRevoked, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp]
    split <;> rfl
  refine ⟨h.tree, h.config, hb ▸ h.live, ?_, ?_, h.enough, h.fits⟩
  · have := total_mark Grant.ids b (fun _ _ => rfl) r.grants
    simp only [markRevoked, this]; exact h.ids
  · have := total_mark Grant.slots b (fun _ _ => rfl) r.grants
    simp only [markRevoked, this]; exact h.slots

/-- A granted block can be recovered, and that takes its grant and no other away. -/
theorem recover_spec {r : Reserve} (h : r.Invariant) (hp : r.pending = []) {b : Block}
    {g : Grant} (hg : r.grant? b = some g) : ∃ r', r.recover b g = .ok r' ∧ r'.Invariant ∧
      r'.allotment = r.allotment ∧ r'.pending = [] ∧ r.grants.Perm (g :: r'.grants) := by
  obtain ⟨hm, hb⟩ := grant?_some hg
  have hperm : r.grants.Perm (g :: r.grants.eraseP (·.block = b)) := perm_eraseP hg
  have hl : b ∈ r.tree.live := h.live.symm.subset (hb ▸ List.mem_map_of_mem hm)
  obtain ⟨tree, ht⟩ := (Cada.BlockTree.release_accepts_iff h.tree b).mpr hl
  have hs := Cada.BlockTree.commit_spec h.tree ht
  have hblocks : tree.blocks = r.tree.blocks := Cada.BlockTree.commit_blocks ht
  unfold recover
  rw [ht]
  refine ⟨_, rfl, ⟨hs.1, hs.2.1.trans h.config, ?_, ?_, ?_, .inl ?_, ?_⟩, rfl, hp, hperm⟩
  · have h1 := (hs.2.2.1.symm.trans h.live).trans (hperm.map _)
    rw [List.map_cons, hb] at h1
    exact h1.cons_inv
  · have := h.ids; rw [total_perm _ hperm, total_cons] at this; simp only [hblocks]; omega
  · have := h.slots; rw [total_perm _ hperm, total_cons] at this; simp only [hblocks]; omega
  · simp only [hp, h.none_aside hp]; exact Cada.BlockTree.splits_nil hs.1
  · simp [hp, demands, Cada.BlockTree.takeAll]

/-- An accepted commit of a step on free memory is the step planned for what is waiting,
or a merge that `tidy` named. -/
theorem commit_cases {r r' : Reserve} {step : Step} (h1 : ∀ b, step ≠ .revoke b)
    (h2 : ∀ b, step ≠ .reset b) (hc : r.commit step = .ok r') :
    (∃ s, r.plan = .ok s ∧ stepOf s = step ∧ r.advance s = .ok r') ∨
      ∃ b, step = .merge b ∧ r.tidy = .ok (.merge b) ∧ r.join b = .ok r' := by
  cases step with
  | revoke b => exact absurd rfl (h1 b)
  | reset b => exact absurd rfl (h2 b)
  | _ =>
    simp only [commit] at hc
    split at hc
    · rename_i s hs
      split at hc
      · rename_i he; exact .inl ⟨s, hs, he, hc⟩
      · cases hc
    · first
      | (cases hc; done)
      | (split at hc
         · rename_i heq ht
           cases heq
           split at hc
           · rename_i he; subst he; exact .inr ⟨_, rfl, ht, hc⟩
           · cases hc
         · cases hc)

/-- What an accepted commit does, step by step. -/
theorem commit_spec {r r' : Reserve} (h : r.Invariant) {step : Step}
    (hc : r.commit step = .ok r') : r'.Invariant ∧ r'.allotment = r.allotment ∧
      match step with
      | .take b => ∃ n rest, b ∈ r.tree.free ∧ r.pending = n :: rest ∧ b.order = n.order ∧
          r'.pending = rest ∧ r'.grants = ⟨b, n.ids, n.slots, false⟩ :: r.grants
      | .split _ | .merge _ => r'.pending = r.pending ∧ r'.grants = r.grants
      | .revoke b => (∃ g ∈ r.grants, g.block = b ∧ g.revoked = false) ∧ r' = r.markRevoked b
      | .reset b => ∃ g, g.block = b ∧ g.revoked = true ∧ r.pending = [] ∧ r'.pending = [] ∧
          r.grants.Perm (g :: r'.grants) := by
  have planned : (∀ b, step ≠ .revoke b) → (∀ b, step ≠ .reset b) →
      (∃ s, r.plan = .ok s ∧ stepOf s = step ∧ r.advance s = .ok r') ∨
        ∃ b, step = .merge b ∧ r.tidy = .ok (.merge b) ∧ r.join b = .ok r' :=
    fun h1 h2 => commit_cases h1 h2 hc
  cases step with
  | revoke b =>
    simp only [commit] at hc
    split at hc
    · cases hc
    · rename_i s hs
      split at hc
      · rename_i he
        cases hc
        obtain ⟨g, hg, ⟨hr, -⟩ | ⟨-, -, h3⟩⟩ := giveBack_ok hs
        · obtain ⟨h1, h2⟩ := grant?_some hg
          exact ⟨markRevoked_spec h b, rfl, ⟨g, h1, h2, hr⟩, rfl⟩
        · rw [he] at h3; cases h3
      · cases hc
  | reset b =>
    simp only [commit] at hc
    split at hc
    · rename_i s g hs hg
      split at hc
      · rename_i he
        subst he
        obtain ⟨g', hg', ⟨-, h3⟩ | ⟨hr, hp, -⟩⟩ := giveBack_ok hs
        · cases h3
        · obtain rfl : g = g' := by rw [hg] at hg'; injection hg'
          obtain ⟨r'', h1, h2, h3, h4, h5⟩ := recover_spec h hp hg
          rw [h1] at hc
          cases hc
          exact ⟨h2, h3, g, (grant?_some hg).2, hr, hp, h4, h5⟩
      · cases hc
    · cases hc
    · cases hc
  | take b =>
    obtain ⟨s, h1, h2, h3⟩ | ⟨_, h', -⟩ := planned (by simp) (by simp)
    case inr => cases h'
    obtain ⟨i1, i2, -, i3⟩ := advance_spec h h1 h3
    cases s <;> simp only [stepOf, Step.take.injEq, reduceCtorEq] at h2
    subst h2
    rcases i3 with ⟨b', n, rest, e, hf, hn, ho, hp, hg⟩ | ⟨-, -, hne⟩
    · cases e; exact ⟨i1, i2, n, rest, hf, hn, ho, hp, hg⟩
    · exact absurd rfl (hne _)
  | split b | merge b =>
    obtain ⟨s, h1, h2, h3⟩ | ⟨b', -, h2, h3⟩ := planned (by simp) (by simp)
    case inr =>
      obtain ⟨q, g1, g2, g3, g4, g5, g6, -⟩ := join_spec h h2
      rw [g1] at h3; cases h3
      exact ⟨g2, g3, g5.trans g4.symm, g6⟩
    obtain ⟨i1, i2, -, i3⟩ := advance_spec h h1 h3
    rcases i3 with ⟨b', n, rest, e, -⟩ | ⟨hp, hg, -⟩
    · subst e; cases h2
    · exact ⟨i1, i2, hp, hg⟩

/-- A tree that nobody has divided has its roots for blocks, and no other. -/
theorem started_blocks {c : Cada.BlockTree.Config} {tree : Cada.BlockTree.State}
    (h : Cada.BlockTree.start c = .ok tree) : tree.nodes = 0 ∧ tree.roots.length = c.roots.length := by
  unfold Cada.BlockTree.start at h
  split at h
  · cases h
    simp only [Cada.BlockTree.State.nodes, List.map_map, List.length_map, and_true]
    induction c.roots with
    | nil => rfl
    | cons _ _ ih => simpa [Cada.BlockTree.Tree.nodes] using ih
  · cases h

theorem start_spec {a : Allotment} {r : Reserve} (h : start a = .ok r) :
    r.Invariant ∧ r.allotment = a ∧ r.grants = [] ∧ r.pending = [] ∧ a.memory.Valid := by
  unfold start at h
  split at h
  · rename_i tree ht
    split at h; · cases h
    split at h; · cases h
    cases h
    obtain ⟨h1, h2, h3⟩ := Cada.BlockTree.start_spec ht
    obtain ⟨h4, h5⟩ := started_blocks ht
    have h6 := Cada.BlockTree.blocks_length tree
    refine ⟨⟨h1, h2, by simp [h3], ?_, ?_, .inl (Cada.BlockTree.splits_nil h1),
      by simp [demands, Cada.BlockTree.takeAll]⟩, rfl, rfl, rfl, h2 ▸ h1.1⟩
    · simp only [total, List.map_nil, List.sum_nil]; omega
    · simp only [total, List.map_nil, List.sum_nil]; omega
  · cases h

theorem ask_spec {r r' : Reserve} (h : r.Invariant) {needs : List Need}
    (ha : r.ask needs = .ok r') : r'.Invariant ∧ r'.allotment = r.allotment ∧
      r'.grants = r.grants ∧ r.pending = [] ∧ r'.pending = largestFirst needs := by
  unfold ask at ha
  simp only at ha
  split at ha; · cases ha
  rename_i hp
  split at ha; · cases ha
  rename_i x hx
  split at ha; · cases ha
  split at ha; · cases ha
  rename_i hi hs
  have hp : r.pending = [] := by simpa using hp
  have h0 := h.none_aside hp
  cases ha
  have key := splitsFor_spec h.tree (demands (largestFirst needs))
  refine ⟨⟨h.tree, h.config, h.live, ?_, ?_, ?_, ⟨x, hx⟩⟩, rfl, rfl, hp, rfl⟩
  · have := h.ids
    simp only [hp, total, List.map_nil, List.sum_nil] at this
    simp only [total_perm Need.ids (largestFirst_perm needs)]
    simp only [total] at *; omega
  · have := h.slots
    simp only [hp, total, List.map_nil, List.sum_nil] at this
    simp only [total_perm Need.slots (largestFirst_perm needs)]
    simp only [total] at *; omega
  · by_cases hn : largestFirst needs = []
    · left
      have : splitsFor r.tree (demands []) = 0 := by
        simp [splitsFor, demands, Cada.BlockTree.splits_nil h.tree]
      simp only [hn, this]
      exact Cada.BlockTree.splits_nil h.tree
    · exact key.imp_right fun h' => ⟨hn, h'⟩

theorem giveUp_spec {r : Reserve} (h : r.Invariant) : r.giveUp.Invariant := by
  unfold giveUp settle
  simp only [ite_true]
  refine ⟨h.tree, h.config, h.live, ?_, ?_, .inl (Cada.BlockTree.splits_nil h.tree),
    by simp [demands, Cada.BlockTree.takeAll]⟩
  · have := h.ids; simp only [total, List.map_nil, List.sum_nil] at *; omega
  · have := h.slots; simp only [total, List.map_nil, List.sum_nil] at *; omega

/-- Giving up changes neither the memory nor the grants, and leaves nothing waiting. -/
theorem giveUp_same (r : Reserve) : r.giveUp.tree = r.tree ∧ r.giveUp.grants = r.grants ∧
    r.giveUp.pending = [] ∧ r.giveUp.allotment = r.allotment :=
  settle_same _

/-- No call, valid or not, breaks a reserve's invariant or changes its allotment. -/
theorem exec_invariant {r : Reserve} (h : r.Invariant) (req : Request) :
    (r.exec req).1.Invariant ∧ (r.exec req).1.allotment = r.allotment := by
  cases req with
  | ask needs =>
    simp only [exec]
    split
    · rename_i h'; exact ⟨(ask_spec h h').1, (ask_spec h h').2.1⟩
    · exact ⟨h, rfl⟩
  | next => simp only [exec]; split <;> exact ⟨h, rfl⟩
  | giveBack b => simp only [exec]; split <;> exact ⟨h, rfl⟩
  | commit step =>
    simp only [exec]
    split
    · rename_i h'; exact ⟨(commit_spec h h').1, (commit_spec h h').2.1⟩
    · exact ⟨h, rfl⟩
  | abort step => exact ⟨h, rfl⟩
  | giveUp => exact ⟨giveUp_spec h, (giveUp_same r).2.2.2⟩
  | tidy => simp only [exec]; split <;> exact ⟨h, rfl⟩

/-- A call that is refused changes nothing. -/
theorem exec_refused {r : Reserve} {req : Request} {e : Refusal}
    (h : (r.exec req).2 = .refused e) : (r.exec req).1 = r := by
  cases req <;> simp only [exec] at h ⊢ <;> (try split at h) <;> simp_all

/-! ## An admitted demand -/

/-- While a demand is waiting there is a next step, and `commit` accepts it. -/
theorem admitted_step {r : Reserve} (h : r.Invariant) (hp : r.pending ≠ []) :
    ∃ step, r.exec .next = (r, .step step) ∧ (r.exec (.commit step)).2 = .done := by
  obtain ⟨n, rest, hn⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨step, tree, hs, hc, hstep⟩ := h.plans hn
  have hplan : r.plan = .ok step := by simp [plan, hn, hs]
  refine ⟨stepOf step, by simp [exec, hplan], ?_⟩
  have hne := Cada.BlockTree.plan_lowest h.tree hs
  have ha : ∃ r', r.advance step = .ok r' := by
    unfold advance; rw [hn, hc]
    cases step with
    | release b => exact hne.elim
    | _ => exact ⟨_, rfl⟩
  obtain ⟨r', ha⟩ := ha
  have hcommit : r.commit (stepOf step) = .ok r' := by
    cases step with
    | release b => exact hne.elim
    | _ => simp [commit, stepOf, hplan, ha]
  simp [exec, hcommit]

/-- **The kernel is never asked for a split without room for its two halves.**  When
`next` names one, two more objects still fit in the domain's ids and slots, beside its
blocks and everything it was granted or promised. -/
theorem split_has_room {r : Reserve} (h : r.Invariant) {b : Block}
    (hs : (r.exec .next).2 = .step (.split b)) :
    r.tree.blocks.length + 2 + total Grant.ids r.grants + total Need.ids r.pending ≤
        r.allotment.ids ∧
      r.tree.blocks.length + 2 + total Grant.slots r.grants + total Need.slots r.pending ≤
        r.allotment.slots := by
  have hplan : r.plan = .ok (.split b) := by
    simp only [exec] at hs
    split at hs
    · rename_i s hp
      cases s <;> simp only [stepOf, Reply.step.injEq, Step.split.injEq, reduceCtorEq] at hs
      rw [hp, hs]
    · cases hs
  obtain ⟨n, rest, hn, hp⟩ := plan_ok hplan
  have hids := h.ids
  have hslots := h.slots
  have : 1 ≤ r.splits := by
    obtain ⟨step, tree, hp', hc, -⟩ := h.plans hn
    rw [hp] at hp'; cases hp'
    rcases h.enough with he | ⟨-, he⟩
    · rw [hn] at he
      rcases Cada.BlockTree.splits_step h.tree he with ⟨_, _, h1, -⟩ | ⟨_, _, m, -, -, h3, -⟩
      · simp only [hp] at h1; cases h1
      · omega
    · have h1 := Cada.BlockTree.commit_nodes h.tree hc
      have h2 := Cada.BlockTree.commit_spec h.tree hc
      have h3 := Cada.BlockTree.nodes_le h2.1
      rw [h2.2.1] at h3
      simp only at h1
      omega
  omega

/-- If the kernel accepts each step that `next` names, an admitted demand ends with
every block it asked for granted, in order. -/
theorem admitted_finishes : ∀ {r : Reserve}, r.Invariant → ∃ steps : List Step,
    let r' := steps.foldl (fun r step => (r.exec (.commit step)).1) r
    r'.pending = [] ∧ r'.grants.map (fun g => (⟨g.block.order, g.ids, g.slots⟩ : Need)) =
      r.pending.reverse ++ r.grants.map (fun g => ⟨g.block.order, g.ids, g.slots⟩) := by
  have key : ∀ (m k : Nat) {r : Reserve}, r.Invariant → r.pending.length = m →
      (∀ n rest, r.pending = n :: rest → r.tree.distance n.order ≤ k) → ∃ steps : List Step,
      let r' := steps.foldl (fun r step => (r.exec (.commit step)).1) r
      r'.pending = [] ∧ r'.grants.map (fun g => (⟨g.block.order, g.ids, g.slots⟩ : Need)) =
        r.pending.reverse ++ r.grants.map (fun g => ⟨g.block.order, g.ids, g.slots⟩) := by
    intro m
    induction m with
    | zero =>
      intro k r _ hm _
      have hp : r.pending = [] := List.length_eq_zero_iff.mp hm
      exact ⟨[], hp, by simp [hp]⟩
    | succ m ihm =>
      intro k
      induction k with
      | zero | succ k ihk =>
        intro r h hm hk
        obtain ⟨n, rest, hn⟩ := List.exists_cons_of_length_eq_add_one hm
        obtain ⟨step, tree, hs, hc, hstep⟩ := h.plans hn
        have hplan : r.plan = .ok step := by simp [plan, hn, hs]
        obtain ⟨st, hnext, hdone⟩ := admitted_step h (by simp [hn])
        obtain rfl : stepOf step = st := by simpa [exec, hplan] using hnext
        have hcom : ∃ r', r.commit (stepOf step) = .ok r' := by
          rcases hx : r.commit (stepOf step) with e | r'
          · simp [exec, hx] at hdone
          · exact ⟨r', rfl⟩
        obtain ⟨r', hcom⟩ := hcom
        have hexec : (r.exec (.commit (stepOf step))).1 = r' := by simp [exec, hcom]
        have hadv : r.advance step = .ok r' := by
          cases step with
          | release b => exact (Cada.BlockTree.plan_lowest h.tree hs).elim
          | _ => simpa [commit, stepOf, hplan] using hcom
        obtain ⟨i1, -, i2, i3⟩ := advance_spec h hplan hadv
        rcases i3 with ⟨b, n', rest', rfl, -, hn', ho, hp', hg'⟩ | ⟨hp', hg', hne⟩
        · rw [hn] at hn'
          cases hn'
          obtain ⟨steps, h1, h2⟩ := ihm (r'.pending.head?.elim 0 fun n => r'.tree.distance n.order)
            i1 (by rw [hp']; simpa [hn] using hm) (fun n rest e => by simp [e])
          refine ⟨stepOf (.take b) :: steps, ?_⟩
          simp only [List.foldl_cons, hexec]
          refine ⟨h1, h2.trans ?_⟩
          simp [hp', hg', hn, ho]
        · have hd : r'.tree.distance n.order < r.tree.distance n.order := by
            rcases hstep with ⟨b, rfl, -⟩ | ⟨-, hlt, -⟩
            · exact absurd rfl (hne b)
            · have ht : r'.tree = tree := by rw [hc] at i2; injection i2 with i2; exact i2.symm
              rw [ht]; exact hlt
          have hb := hk n rest hn
          first
            | omega
            | (obtain ⟨steps, h1, h2⟩ := ihk i1 (by rw [hp']; exact hm) (fun n' rest' e => by
                rw [hp', hn] at e; cases e; omega)
               refine ⟨stepOf step :: steps, ?_⟩
               simp only [List.foldl_cons, hexec]
               exact ⟨h1, h2.trans (by rw [hp', hg'])⟩)
  intro r h
  exact key _ (r.pending.head?.elim 0 fun n => r.tree.distance n.order) h rfl
    (fun n rest e => by simp [e])

end Reserve

/-! ## Every domain -/

/-- What every state that can be reached satisfies. -/
structure Invariant (s : State) : Prop where
  /-- Each domain's reserve is sound. -/
  each : ∀ r ∈ s, r.Invariant
  /-- No two roots, of one domain or of two, share a byte. -/
  apart : (roots (s.map (·.allotment))).Pairwise Block.Disjoint

theorem startAll_spec : ∀ {domains : List Allotment} {s : State}, startAll domains = .ok s →
    s.map (·.allotment) = domains ∧ ∀ r ∈ s, r.Invariant ∧ r.grants = [] ∧ r.pending = []
  | [], s, h => by cases h; simp
  | a :: rest, s, h => by
    unfold startAll at h
    split at h
    · rename_i r s' hr hs
      cases h
      obtain ⟨h1, h2, h3, h4, -⟩ := Reserve.start_spec hr
      obtain ⟨g1, g2⟩ := startAll_spec hs
      refine ⟨by simp [h2, g1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1, h3, h4⟩
      · exact g2 x hx
    · cases h
    · cases h

/-- Each domain's tree is the one Cada starts on its memory. -/
theorem started {domains : List Allotment} {s : State} (h : start domains = .ok s) :
    ∀ r ∈ s, Cada.BlockTree.start r.allotment.memory = .ok r.tree := by
  have key : ∀ {domains : List Allotment} {s : State}, startAll domains = .ok s →
      ∀ r ∈ s, Cada.BlockTree.start r.allotment.memory = .ok r.tree := by
    intro domains
    induction domains with
    | nil => intro s h; cases h; simp
    | cons a rest ih =>
      intro s h
      unfold startAll at h
      split at h
      · rename_i q s' hq hs
        cases h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · unfold Reserve.start at hq
          split at hq
          · rename_i ht
            split at hq; · cases hq
            split at hq; · cases hq
            cases hq; exact ht
          · cases hq
        · exact ih hs r hr
      · cases h
      · cases h
  unfold start at h
  split at h
  · exact key h
  · cases h

/-- Every domain starts with its own allotment and nothing granted. -/
theorem start_spec {domains : List Allotment} {s : State} (h : start domains = .ok s) :
    Invariant s ∧ s.map (·.allotment) = domains ∧ ∀ r ∈ s, r.grants = [] ∧ r.pending = [] := by
  unfold start at h
  split at h
  · rename_i hd
    obtain ⟨h1, h2⟩ := startAll_spec h
    exact ⟨⟨fun r hr => (h2 r hr).1, h1 ▸ hd⟩, h1, fun r hr => (h2 r hr).2⟩
  · cases h

theorem exec_self {s : State} {d : Nat} {r : Reserve} (h : s[d]? = some r) (req : Request) :
    exec s d req = (s.set d (r.exec req).1, (r.exec req).2) := by simp [exec, h]

/-- What a call does to its own domain's reserve. -/
theorem exec_getElem?_self (s : State) (d : Nat) (req : Request) :
    (exec s d req).1[d]? = (s[d]?).map fun r => (r.exec req).1 := by
  rcases h : s[d]? with _ | r
  · simp [exec, h]
  · rw [exec_self h, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]; rfl

/-- A call changes no other domain's reserve. -/
theorem exec_getElem?_other (s : State) {d e : Nat} (h : d ≠ e) (req : Request) :
    (exec s d req).1[e]? = s[e]? := by
  rcases hd : s[d]? with _ | r
  · simp [exec, hd]
  · rw [exec_self hd, List.getElem?_set_ne h]

/-- No call, valid or not, breaks the invariant or changes an allotment. -/
theorem exec_invariant {s : State} (h : Invariant s) (d : Nat) (req : Request) :
    Invariant (exec s d req).1 ∧
      (exec s d req).1.map (·.allotment) = s.map (·.allotment) := by
  rcases hd : s[d]? with _ | r
  · simpa [exec, hd] using h
  · have hm : r ∈ s := List.mem_of_getElem? hd
    obtain ⟨h1, h2⟩ := Reserve.exec_invariant (h.each r hm) req
    have ha : (s.set d (r.exec req).1).map (·.allotment) = s.map (·.allotment) := by
      rw [List.map_set, h2]
      apply List.ext_getElem?
      intro i
      by_cases hi : d = i
      · subst hi
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hd
        rw [List.getElem?_set_self (by simpa using hl)]
        simp [hl]
      · rw [List.getElem?_set_ne hi]
    rw [exec_self hd]
    refine ⟨⟨fun x hx => ?_, ha ▸ h.apart⟩, ha⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.each x hx
    · exact h1

theorem run_invariant {s : State} (h : Invariant s) (reqs : List (Nat × Request)) :
    Invariant (run s reqs) ∧ (run s reqs).map (·.allotment) = s.map (·.allotment) := by
  induction reqs generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons x reqs ih =>
    obtain ⟨h1, h2⟩ := exec_invariant h x.1 x.2
    exact ⟨(ih h1).1, (ih h1).2.trans h2⟩

theorem mem_held {s : State} {d : Nat} {g : Grant} :
    g ∈ held s d ↔ ∃ r, s[d]? = some r ∧ g ∈ r.grants := by
  unfold held; split <;> simp_all

/-- A block inside one domain's root shares no byte with one inside another's. -/
theorem Invariant.across {s : State} (h : Invariant s) {d e : Nat} (hne : d ≠ e) {r q : Reserve}
    (hr : s[d]? = some r) (hq : s[e]? = some q) {a b : Block}
    (ha : ∃ x ∈ r.tree.config.roots, a.Inside x) (hb : ∃ y ∈ q.tree.config.roots, b.Inside y) :
    a.Disjoint b := by
  have hp := h.apart
  unfold roots at hp
  rw [List.flatMap_map, List.pairwise_flatMap] at hp
  have hp := List.pairwise_iff_getElem.mp hp.2
  obtain ⟨hd, er⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨he, eq⟩ := List.getElem?_eq_some_iff.mp hq
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  rw [(h.each r (List.mem_of_getElem? hr)).config] at hx
  rw [(h.each q (List.mem_of_getElem? hq)).config] at hy
  have hxy : x.Disjoint y ∨ y.Disjoint x := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact .inl (hp d e hd he hlt x (er ▸ hx) y (eq ▸ hy))
    · exact .inr (hp e d he hd hlt y (eq ▸ hy) x (er ▸ hx))
  simp only [Block.Disjoint, Block.Inside] at *
  omega

theorem Reserve.Invariant.inside {r : Reserve} (h : r.Invariant) {g : Grant} (hg : g ∈ r.grants) :
    ∃ x ∈ r.tree.config.roots, g.block.Inside x :=
  (Cada.BlockTree.live_geometry h.tree (h.live.symm.subset (List.mem_map_of_mem hg))).2.1

theorem Reserve.Invariant.pairwise {r : Reserve} (h : r.Invariant) :
    r.grants.Pairwise fun a b => a.block.Disjoint b.block :=
  List.pairwise_map.mp
    ((h.live.pairwise_iff Block.Disjoint.symm).mp (Cada.BlockTree.live_pairwise h.tree))

/-- **No two granted blocks share a byte**, after any calls by any domains, whether
one domain holds both or two do. -/
theorem grants_disjoint {domains : List Allotment} {s : State} (h : start domains = .ok s)
    (reqs : List (Nat × Request)) {d e i j : Nat} {a b : Grant}
    (ha : (held (run s reqs) d)[i]? = some a) (hb : (held (run s reqs) e)[j]? = some b)
    (hne : d ≠ e ∨ i ≠ j) :
    a.block.offset + 2 ^ a.block.order ≤ b.block.offset ∨
      b.block.offset + 2 ^ b.block.order ≤ a.block.offset := by
  have hi := (run_invariant (start_spec h).1 reqs).1
  obtain ⟨r, hr, har⟩ := mem_held.mp (List.mem_of_getElem? ha)
  obtain ⟨q, hq, hbq⟩ := mem_held.mp (List.mem_of_getElem? hb)
  have hir := hi.each r (List.mem_of_getElem? hr)
  by_cases hde : d = e
  · subst hde
    have hij : i ≠ j := by omega
    simp only [held, hr] at ha hb
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have hp := List.pairwise_iff_getElem.mp hir.pairwise
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hp i j li lj hlt
    · exact (hp j i lj li hlt).symm
  · exact hi.across hde hr hq (hir.inside har)
      ((hi.each q (List.mem_of_getElem? hq)).inside hbq)

/-- **Nothing is lost or made.**  After any calls, a domain's bytes, ids and slots
are what it was allotted.  Its ids and slots are those of its blocks, divided or not,
what it holds, what is promised to its demand, two for each split that is still to come,
and what is left. -/
theorem reserve_conserved {domains : List Allotment} {s : State} (h : start domains = .ok s)
    (reqs : List (Nat × Request)) {d : Nat} {r : Reserve} (hr : (run s reqs)[d]? = some r) :
    ∃ a, domains[d]? = some a ∧
      total (2 ^ ·.block.order) r.grants + total (2 ^ ·.order) r.tree.free =
        total (2 ^ ·.order) a.memory.roots ∧
      r.tree.blocks.length + total Grant.ids r.grants + total Need.ids r.pending +
        2 * r.splits + r.ids = a.ids ∧
      r.tree.blocks.length + total Grant.slots r.grants + total Need.slots r.pending +
        2 * r.splits + r.slots = a.slots := by
  obtain ⟨h1, h2, -⟩ := start_spec h
  obtain ⟨g1, g2⟩ := run_invariant h1 reqs
  have hi := g1.each r (List.mem_of_getElem? hr)
  refine ⟨r.allotment, ?_, ?_, ?_, ?_⟩
  · rw [← h2, ← g2, List.getElem?_map, hr]; rfl
  · have hb := Cada.BlockTree.bytes_conserved hi.tree
    rw [hi.config] at hb
    have hl : Cada.bytes r.tree.live = total (2 ^ ·.block.order) r.grants := by
      have := (hi.live.map Block.size).sum_nat
      simpa [Cada.bytes, total, Function.comp_def, Block.size] using this
    rw [hl] at hb
    exact hb
  · exact hi.ids
  · exact hi.slots

/-- **A call depends only on its own domain's reserve**: two states that agree there
give the same answer and agree there afterwards, and no other domain is touched. -/
theorem grantResult_local {s t : State} {d : Nat} (h : s[d]? = t[d]?) (req : Request) :
    (exec s d req).2 = (exec t d req).2 ∧ (exec s d req).1[d]? = (exec t d req).1[d]? ∧
      ∀ e, d ≠ e → (exec s d req).1[e]? = s[e]? := by
  refine ⟨?_, ?_, fun e he => exec_getElem?_other s he req⟩
  · simp only [exec, h]; split <;> rfl
  · rw [exec_getElem?_self, exec_getElem?_self, h]

/-- So a domain's reserve after any history is what its own calls alone make it. -/
theorem run_local (s : State) (reqs : List (Nat × Request)) (d : Nat) :
    (run s reqs)[d]? = (run s (reqs.filter (·.1 = d)))[d]? := by
  have key : ∀ (reqs : List (Nat × Request)) (s t : State), s[d]? = t[d]? →
      (run s reqs)[d]? = (run t (reqs.filter (·.1 = d)))[d]? := by
    intro reqs
    induction reqs with
    | nil => intro s t h; exact h
    | cons x reqs ih =>
      intro s t h
      by_cases hx : x.1 = d
      · rw [List.filter_cons_of_pos (by simpa using hx)]
        subst hx
        exact ih _ _ (grantResult_local h x.2).2.1
      · rw [List.filter_cons_of_neg (by simpa using hx)]
        exact ih _ _ ((exec_getElem?_other s hx x.2).trans h)
  exact key reqs s s rfl

theorem set_self {s : State} {d : Nat} {r : Reserve} (h : s[d]? = some r) : s.set d r = s := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hl

/-- **A step the kernel refused changes nothing.** -/
theorem abort_unchanged (s : State) (d : Nat) (step : Step) : (exec s d (.abort step)).1 = s := by
  rcases h : s[d]? with _ | r
  · simp [exec, h]
  · rw [exec_self h]; exact set_self h

/-- A call that is refused changes nothing. -/
theorem refused_unchanged {s : State} {d : Nat} {req : Request} {e : Refusal}
    (h : (exec s d req).2 = .refused e) : (exec s d req).1 = s := by
  rcases hd : s[d]? with _ | r
  · simp [exec, hd]
  · rw [exec_self hd] at h ⊢
    simp only at h ⊢
    rw [Reserve.exec_refused h]; exact set_self hd

end Odo.Spec.Grant
