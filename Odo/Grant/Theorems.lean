-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Cada.BlockTree.MostSplits.Theorems
import Cada.BlockTree.Refinement
import Cada.BlockTree.Theorems
import Odo.Grant.Spec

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

/-! ## The splits set aside -/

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

/-- The number that `ask` sets aside is the exact one when splits alone can serve the
demand. -/
theorem mostSplits_exact {tree : Cada.BlockTree.State} {ds : List Cada.BlockTree.Demand}
    {n : Nat} (h : Cada.BlockTree.splits tree ds = .ok n) :
    Cada.BlockTree.mostSplits tree ds = n := by
  simp [Cada.BlockTree.mostSplits, h]

/-- The order of a demand does not matter to the most splits it can need. -/
theorem mostSplits_largestFirst (tree : Cada.BlockTree.State) (needs : List Need) :
    Cada.BlockTree.mostSplits tree (demands (largestFirst needs)) =
      Cada.BlockTree.mostSplits tree (demands needs) := by
  unfold Cada.BlockTree.mostSplits
  rw [Cada.BlockTree.splits_perm (demands_perm needs), ((demands_perm needs).map _).sum_nat]

/-! ## One step towards a demand -/

section

open Cada.BlockTree (Demand Drive cheapest cheapest_refuses_iff cheapest_spec cheapest_stays commit
  commit_spec driveBy enough_driveCheapest fits fits_available fits_driveCheapest planCheapest
  plan_refuses_iff splitsLeft stepAt stepAt_isOk_iff stepAt_progress)

/-- How many steps come before the take of the block that `next` goes for, when a block
of order `k` is wanted. -/
noncomputable def stepsTo (tree : Cada.BlockTree.State) (k : Nat) : Nat :=
  match cheapest tree k with
  | .ok (b, _) => tree.stepsAt b
  | .error _ => 0

/-- What the planned step does for the demand `d`, with `rest` to come after it.  It takes
a block for `d`, or it changes nothing that is held and leaves fewer steps.  What is left
of the demand still fits, and only a split uses up one of the splits it can need. -/
def Serves (tree : Cada.BlockTree.State) (d : Demand) (rest : List Demand)
    (step : Cada.BlockTree.Step) (tree' : Cada.BlockTree.State) : Prop :=
  let left := splitsLeft planCheapest tree (d :: rest)
  match step with
  | .take b => b.order = d.order ∧ fits tree' rest = .ok () ∧
      splitsLeft planCheapest tree' rest ≤ left
  | .split _ => tree'.live = tree.live ∧ stepsTo tree' d.order < stepsTo tree d.order ∧
      fits tree' (d :: rest) = .ok () ∧ splitsLeft planCheapest tree' (d :: rest) + 1 ≤ left
  | .merge _ => tree'.live = tree.live ∧ stepsTo tree' d.order < stepsTo tree d.order ∧
      fits tree' (d :: rest) = .ok () ∧ splitsLeft planCheapest tree' (d :: rest) ≤ left
  | .release _ => False

/-- A kernel that accepts one step, and refuses the next one. -/
noncomputable def acceptsOne (first : Bool) (_ : Cada.BlockTree.Step) : Bool × Bool :=
  (false, first)

/-- A demand that fits has a next step, which the block tree accepts and which serves it.
Cada promises this for its whole loop, and with `acceptsOne` the loop makes one step. -/
theorem planned_step {tree : Cada.BlockTree.State} (h : tree.Invariant) {d : Demand}
    {rest : List Demand} (hsort : ∀ e ∈ rest, e.order ≤ d.order)
    (hf : fits tree (d :: rest) = .ok ()) :
    ∃ step tree', planCheapest tree d.order = .ok step ∧ commit tree step = .ok tree' ∧
      Serves tree d rest step tree' := by
  obtain ⟨hk, b₀, hb₀⟩ := fits_available h (List.mem_cons_self ..) hf
  -- There is a cheapest block, and a step towards it.
  rcases hx : cheapest tree d.order with e | ⟨b, m⟩
  · rcases (plan_refuses_iff h _ e).mp ((cheapest_refuses_iff h _ e).mp hx) with
      ⟨h', -⟩ | ⟨-, h', -⟩
    · omega
    · exact absurd ⟨b₀, hb₀⟩ h'
  have hc := cheapest_spec h d.order
  rw [hx] at hc
  obtain ⟨-, ho, hav, -, -⟩ := hc
  obtain ⟨step, hst⟩ := (stepAt_isOk_iff h b).mpr ⟨hav, by omega⟩
  obtain ⟨tree', hcom, hkind⟩ := stepAt_progress h hst
  have hp : planCheapest tree d.order = .ok step := by simp only [planCheapest, hx, hst]
  refine ⟨step, tree', hp, hcom, ?_⟩
  -- Cada's loop, with a kernel that accepts this step and no other.
  have hfits := fits_driveCheapest acceptsOne true h hsort hf
  have henough := enough_driveCheapest acceptsOne true h (d := d) (rest := rest) (Nat.le_refl _)
  obtain ⟨f, hfuel⟩ : ∃ f, tree.config.stepBound d.order = f + 1 := ⟨_, rfl⟩
  simp only [hfuel, driveBy, hp, hcom, acceptsOne] at hfits henough
  rcases hkind with ⟨rfl, -, -⟩ | ⟨hstep, hlive, hless, -⟩
  · simp only [Drive.made, reduceCtorEq, false_and, exists_false, or_false,
      Except.ok.injEq] at hfits henough
    obtain ⟨-, _, -, -, -, h4⟩ := hfits
    refine ⟨ho, h4, ?_⟩
    obtain ⟨-, m, h1, h2⟩ := henough
    simp [Cada.BlockTree.Step.isSplit] at h1
    omega
  · -- The second step is refused, so the loop leaves the state after the first.
    have hne : ∀ c, step ≠ .take c := by
      rintro c rfl; rcases hstep with h' | ⟨_, h'⟩ <;> cases h'
    have hnext := cheapest_stays h hx hst hcom hne
    have hs' := (commit_spec h hcom).1
    have hcfg := (commit_spec h hcom).2.1
    have hmeasure : stepsTo tree' d.order < stepsTo tree d.order := by
      simp only [stepsTo, hx, hnext]; omega
    obtain ⟨step₂, hst₂⟩ : ∃ step₂, planCheapest tree' d.order = .ok step₂ := by
      have := cheapest_spec hs' d.order
      rw [hnext] at this
      obtain ⟨h1, -, h2, -⟩ := this
      obtain ⟨step₂, h3⟩ := (stepAt_isOk_iff hs' b).mpr ⟨h2, by omega⟩
      exact ⟨step₂, by simp only [planCheapest, hnext, h3]⟩
    cases step with
    | take c => exact absurd rfl (hne c)
    | release c => rcases hstep with h' | ⟨_, h'⟩ <;> cases h'
    | _ =>
      cases f with
      | zero => simp [driveBy] at hfits
      | succ f =>
        simp only [driveBy, hst₂, acceptsOne, Drive.made, reduceCtorEq, false_and, exists_false,
          false_or] at hfits henough
        obtain ⟨-, _, -, -, h4⟩ := hfits
        refine ⟨hlive, hmeasure, h4, ?_⟩
        obtain ⟨-, m, h1, h2⟩ := henough
        simp [Cada.BlockTree.Step.isSplit] at h1
        omega

end

/-! ## One call -/

namespace Reserve

/-- Settling changes neither the memory nor the grants nor what is waiting. -/
theorem settle_same (r : Reserve) : r.settle.tree = r.tree ∧ r.settle.grants = r.grants ∧
    r.settle.pending = r.pending ∧ r.settle.allotment = r.allotment := by
  unfold settle; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Settling gives a reserve its invariant when only a demand that has ended had more set
aside than it used. -/
theorem settle_spec {r : Reserve} (tree : r.tree.Invariant)
    (config : r.tree.config = r.allotment.memory)
    (live : r.tree.live.Perm (r.grants.map (·.block)))
    (ids : r.tree.blocks.length + total Grant.ids r.grants + total Need.ids r.pending +
      2 * r.splits + r.ids = r.allotment.ids)
    (slots : r.tree.blocks.length + total Grant.slots r.grants + total Need.slots r.pending +
      2 * r.splits + r.slots = r.allotment.slots)
    (enough : Cada.BlockTree.splitsLeft Cada.BlockTree.planCheapest r.tree
      (demands r.pending) ≤ r.splits)
    (sorted : (demands r.pending).Pairwise fun a b => b.order ≤ a.order)
    (fits : Cada.BlockTree.fits r.tree (demands r.pending) = .ok ()) :
    r.settle.Invariant := by
  unfold settle
  split
  · rename_i hp
    refine ⟨tree, config, live, ?_, ?_, ?_, fun _ => rfl, sorted, fits⟩
    · simp only; omega
    · simp only; omega
    · simp [hp, demands, Cada.BlockTree.splitsLeft]
  · rename_i hp
    exact ⟨tree, config, live, ids, slots, enough, fun h => absurd h hp, sorted, fits⟩

/-- With nothing waiting, what the invariant says of the demand holds. -/
theorem nothing_waiting {tree : Cada.BlockTree.State} (h : tree.Invariant) (n : Nat) :
    Cada.BlockTree.splitsLeft Cada.BlockTree.planCheapest tree (demands []) ≤ n ∧
      ((demands []).Pairwise fun a b => b.order ≤ a.order) ∧
      Cada.BlockTree.fits tree (demands []) = .ok () :=
  ⟨by simp [demands, Cada.BlockTree.splitsLeft], .nil,
    (Cada.BlockTree.fits_ok_iff h _).mpr ⟨by simp [demands], [], by simp [demands]⟩⟩

/-- What the demand still asks for has memory, so its next step is planned and
the block tree accepts it. -/
theorem Invariant.plans {r : Reserve} (h : r.Invariant) {n : Need} {rest : List Need}
    (hp : r.pending = n :: rest) : ∃ step tree,
      Cada.BlockTree.planCheapest r.tree n.order = .ok step ∧
      Cada.BlockTree.commit r.tree step = .ok tree ∧
      Serves r.tree ⟨0, n.order⟩ (demands rest) step tree := by
  have hsorted := h.sorted
  have hfits := h.fits
  rw [hp] at hsorted hfits
  exact planned_step h.tree (List.pairwise_cons.mp hsorted).1 hfits

theorem plan_ok {r : Reserve} {step : Cada.BlockTree.Step} (h : r.plan = .ok step) :
    ∃ n rest, r.pending = n :: rest ∧ Cada.BlockTree.planCheapest r.tree n.order = .ok step := by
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
  have hcount : tree.blocks.length = 2 * tree.nodes + r.tree.roots.length := by
    rw [Cada.BlockTree.blocks_length, Cada.BlockTree.roots_length hspec.2.1]
  have hbefore := Cada.BlockTree.blocks_length r.tree
  have hnodes := Cada.BlockTree.commit_nodes h.tree hc
  have hids := h.ids
  have hslots := h.slots
  have henough := h.enough
  have hsorted := h.sorted
  have hne : r.pending ≠ [] := by simp [hn]
  have hd : demands r.pending = ⟨0, n.order⟩ :: demands rest := by rw [hn]; rfl
  rw [hd] at henough hsorted
  unfold advance at ha
  rw [hn, hc] at ha
  cases step with
  | release b => cases ha
  | take b =>
    obtain ⟨ho, hf, hleft⟩ := hstep
    simp only [Except.ok.injEq] at ha
    subst ha
    obtain ⟨e1, e2, e3, e4⟩ := settle_same { r with
      tree, pending := rest, grants := ⟨b, n.ids, n.slots, false⟩ :: r.grants }
    simp only at hnodes
    simp only [hn, total_cons] at hids hslots
    refine ⟨settle_spec hspec.1 (hspec.2.1.trans h.config) (hspec.2.2.1.trans (h.live.cons b))
      ?_ ?_ (Nat.le_trans hleft henough) (List.pairwise_cons.mp hsorted).2 hf, e4,
      by rw [e1]; exact hc, .inl ⟨b, n, rest, rfl, ?_, hn, ho, e3, e2⟩⟩
    · simp only [total_cons]; omega
    · simp only [total_cons]; omega
    · exact (Cada.BlockTree.take_step_accepts_iff h.tree b).mp ⟨tree, hc⟩
  | split b | merge b =>
    obtain ⟨hl, -, hf, hleft⟩ := hstep
    simp only [Except.ok.injEq] at ha
    rw [← hn] at ha
    subst ha
    simp only at hnodes
    refine ⟨⟨hspec.1, hspec.2.1.trans h.config, hl ▸ h.live, ?_, ?_, ?_, fun h' => absurd h' hne,
      h.sorted, by simp only [hd]; exact hf⟩, rfl, hc, .inr ⟨rfl, rfl, by simp⟩⟩
    · simp only; omega
    · simp only; omega
    · simp only [hd]; omega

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
  have h0 := h.idle hp
  refine ⟨{ r with tree, ids := r.ids + 2, slots := r.slots + 2 }, by unfold join; rw [hc],
    ⟨hi, hcfg.trans h.config, hl ▸ h.live, ?_, ?_, ?_, fun _ => h0, ?_, ?_⟩,
    rfl, hp, hp, rfl, hc, hn⟩
  · simp only; omega
  · simp only; omega
  all_goals simp only [hp]
  · exact (nothing_waiting hi _).1
  · exact (nothing_waiting hi 0).2.1
  · exact (nothing_waiting hi 0).2.2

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
  refine ⟨h.tree, h.config, hb ▸ h.live, ?_, ?_, h.enough, h.idle, h.sorted, h.fits⟩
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
  refine ⟨_, rfl, ⟨hs.1, hs.2.1.trans h.config, ?_, ?_, ?_, ?_, h.idle, ?_, ?_⟩, rfl, hp, hperm⟩
  · have h1 := (hs.2.2.1.symm.trans h.live).trans (hperm.map _)
    rw [List.map_cons, hb] at h1
    exact h1.cons_inv
  · have := h.ids; rw [total_perm _ hperm, total_cons] at this; simp only [hblocks]; omega
  · have := h.slots; rw [total_perm _ hperm, total_cons] at this; simp only [hblocks]; omega
  all_goals simp only [hp]
  · exact (nothing_waiting hs.1 _).1
  · exact (nothing_waiting hs.1 0).2.1
  · exact (nothing_waiting hs.1 0).2.2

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

theorem start_spec {a : Allotment} {r : Reserve} (h : start a = .ok r) :
    r.Invariant ∧ r.allotment = a ∧ r.grants = [] ∧ r.pending = [] ∧ a.memory.Valid := by
  unfold start at h
  split at h
  · rename_i tree ht
    split at h; · cases h
    split at h; · cases h
    cases h
    obtain ⟨h1, h2, h3⟩ := Cada.BlockTree.start_spec ht
    obtain ⟨h4, h5⟩ := Cada.BlockTree.started_blocks ht
    have h6 := Cada.BlockTree.blocks_length tree
    refine ⟨⟨h1, h2, by simp [h3], ?_, ?_, (nothing_waiting h1 _).1, fun _ => rfl,
      (nothing_waiting h1 0).2.1, (nothing_waiting h1 0).2.2⟩, rfl, rfl, rfl, h2 ▸ h1.1⟩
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
  have h0 := h.idle hp
  cases ha
  refine ⟨⟨h.tree, h.config, h.live, ?_, ?_, (Cada.BlockTree.splitsLeft_le h.tree _).2,
    fun hn => ?_, largestFirst_sorted needs, hx⟩, rfl, rfl, hp, rfl⟩
  · have := h.ids
    simp only [hp, total, List.map_nil, List.sum_nil] at this
    simp only [total_perm Need.ids (largestFirst_perm needs)]
    simp only [total] at *; omega
  · have := h.slots
    simp only [hp, total, List.map_nil, List.sum_nil] at this
    simp only [total_perm Need.slots (largestFirst_perm needs)]
    simp only [total] at *; omega
  · simp only at hn ⊢
    rw [hn]; exact mostSplits_exact (Cada.BlockTree.splits_nil h.tree)

theorem giveUp_spec {r : Reserve} (h : r.Invariant) : r.giveUp.Invariant := by
  unfold giveUp settle
  simp only [ite_true]
  refine ⟨h.tree, h.config, h.live, ?_, ?_, (nothing_waiting h.tree _).1, fun _ => rfl,
    (nothing_waiting h.tree 0).2.1, (nothing_waiting h.tree 0).2.2⟩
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
  have ha : ∃ r', r.advance step = .ok r' := by
    unfold advance; rw [hn, hc]
    cases step with
    | release b => exact hstep.elim
    | _ => exact ⟨_, rfl⟩
  obtain ⟨r', ha⟩ := ha
  have hcommit : r.commit (stepOf step) = .ok r' := by
    cases step with
    | release b => exact hstep.elim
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
    obtain ⟨step, tree, hp', -, hstep⟩ := h.plans hn
    rw [hp] at hp'; cases hp'
    have henough := h.enough
    rw [hn] at henough
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 _) hstep.2.2.2) henough
  omega

/-- If the kernel accepts each step that `next` names, an admitted demand ends with
every block it asked for granted, in order. -/
theorem admitted_finishes : ∀ {r : Reserve}, r.Invariant → ∃ steps : List Step,
    let r' := steps.foldl (fun r step => (r.exec (.commit step)).1) r
    r'.pending = [] ∧ r'.grants.map (fun g => (⟨g.block.order, g.ids, g.slots⟩ : Need)) =
      r.pending.reverse ++ r.grants.map (fun g => ⟨g.block.order, g.ids, g.slots⟩) := by
  have key : ∀ (m k : Nat) {r : Reserve}, r.Invariant → r.pending.length = m →
      (∀ n rest, r.pending = n :: rest → stepsTo r.tree n.order ≤ k) → ∃ steps : List Step,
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
          | release b => exact hstep.elim
          | _ => simpa [commit, stepOf, hplan] using hcom
        obtain ⟨i1, -, i2, i3⟩ := advance_spec h hplan hadv
        rcases i3 with ⟨b, n', rest', rfl, -, hn', ho, hp', hg'⟩ | ⟨hp', hg', hne⟩
        · rw [hn] at hn'
          cases hn'
          obtain ⟨steps, h1, h2⟩ := ihm (r'.pending.head?.elim 0 fun n => stepsTo r'.tree n.order)
            i1 (by rw [hp']; simpa [hn] using hm) (fun n rest e => by simp [e])
          refine ⟨stepOf (.take b) :: steps, ?_⟩
          simp only [List.foldl_cons, hexec]
          refine ⟨h1, h2.trans ?_⟩
          simp [hp', hg', hn, ho]
        · have hd : stepsTo r'.tree n.order < stepsTo r.tree n.order := by
            have ht : r'.tree = tree := by rw [hc] at i2; injection i2 with i2; exact i2.symm
            rw [ht]
            cases step with
            | take b => exact absurd rfl (hne b)
            | release b => exact hstep.elim
            | _ => exact hstep.2.1
          have hb := hk n rest hn
          first
            | omega
            | (obtain ⟨steps, h1, h2⟩ := ihk i1 (by rw [hp']; exact hm) (fun n' rest' e => by
                rw [hp', hn] at e; cases e; omega)
               refine ⟨stepOf step :: steps, ?_⟩
               simp only [List.foldl_cons, hexec]
               exact ⟨h1, h2.trans (by rw [hp', hg'])⟩)
  intro r h
  exact key _ (r.pending.head?.elim 0 fun n => stepsTo r.tree n.order) h rfl
    (fun n rest e => by simp [e])

end Reserve

/-! ## Every domain -/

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

namespace Odo.Spec.Grant

open Cada (Block)

/-! ## A block is held until its reset -/

namespace Reserve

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

namespace Reserve

/-- `ask` checks the memory, then the ids and then the slots. -/
theorem ask_ok_iff {r : Reserve} (hp : r.pending = []) (needs : List Need) :
    (∃ r', r.ask needs = .ok r') ↔
      Cada.BlockTree.fits r.tree (demands (largestFirst needs)) = .ok () ∧
      total Need.ids needs + 2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.ids ∧
      total Need.slots needs + 2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.slots := by
  unfold ask
  simp only [mostSplits_largestFirst]
  rw [ite_eq_right (by simp [hp])]
  rcases ht : Cada.BlockTree.fits r.tree (demands (largestFirst needs)) with e | x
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
      total Need.ids needs + 2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.ids ∧
      total Need.slots needs + 2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.slots ∧
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b := by
  have hperm := demands_perm needs
  have key : Cada.BlockTree.fits r.tree (demands (largestFirst needs)) = .ok () ↔
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b := by
    rw [Cada.BlockTree.fits_perm hperm, Cada.BlockTree.fits_ok_iff h.tree]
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
  rw [ask_ok_iff hp]
  constructor
  · rintro ⟨hx, h1, h2⟩
    obtain ⟨n, hn⟩ := Cada.BlockTree.splits_of_merged h.tree hm hx
    rw [Cada.BlockTree.splits_perm (demands_perm needs)] at hn
    rw [mostSplits_exact hn] at h1 h2
    exact ⟨n, hn, h1, h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    have hs := mostSplits_exact hn
    rw [← Cada.BlockTree.splits_perm (demands_perm needs)] at hn
    obtain ⟨placed, s', hx, -⟩ := Cada.BlockTree.splits_takeAll h.tree hn
    exact ⟨(Cada.BlockTree.takeAll_iff_fits h.tree (largestFirst_sorted needs)).mp ⟨_, hx⟩,
      by omega, by omega⟩

end Reserve

/-! ## Returning everything -/

namespace Reserve

/-- With nothing granted and nothing waiting, a demand is admitted exactly when its
ids and slots were allotted, beside those of the domain's blocks and of the blocks that
splits can add, no block is below the smallest, and for every order
the blocks of that order or more fit in the roots of that order or more. -/
theorem ask_accepts_iff_counted {r : Reserve} (h : r.Invariant) (hg : r.grants = [])
    (hp : r.pending = []) (needs : List Need) : (∃ r', r.ask needs = .ok r') ↔
      r.tree.blocks.length + total Need.ids needs +
        2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.allotment.ids ∧
      r.tree.blocks.length + total Need.slots needs +
        2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.allotment.slots ∧
      (∀ n ∈ needs, r.allotment.memory.minOrder ≤ n.order) ∧
      ∀ k, total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) ≤
        total (2 ^ ·.order) (r.allotment.memory.roots.filter (k ≤ ·.order)) := by
  have hids : r.tree.blocks.length + r.ids = r.allotment.ids := by
    simpa [hg, hp, total, h.idle hp] using h.ids
  have hslots : r.tree.blocks.length + r.slots = r.allotment.slots := by
    simpa [hg, hp, total, h.idle hp] using h.slots
  have hlive : r.tree.live = [] := by simpa [hg] using h.live
  have hmin : r.tree.minOrder = r.allotment.memory.minOrder :=
    congrArg Cada.BlockTree.Config.minOrder h.config
  have hperm := largestFirst_perm needs
  have hbytes : ∀ k, Cada.BlockTree.demandBytes k (demands (largestFirst needs)) =
      total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) := by
    intro k
    rw [← total_perm _ (hperm.filter _)]
    simp [Cada.BlockTree.demandBytes, demands, total, List.filter_map, Function.comp_def]
  have fits : Cada.BlockTree.fits r.tree (demands (largestFirst needs)) = .ok () ↔
      (∀ n ∈ needs, r.allotment.memory.minOrder ≤ n.order) ∧
      ∀ k, total (2 ^ ·.order) (needs.filter (k ≤ ·.order)) ≤
        total (2 ^ ·.order) (r.allotment.memory.roots.filter (k ≤ ·.order)) := by
    rw [← Cada.BlockTree.takeAll_iff_fits h.tree (largestFirst_sorted needs)]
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
  have hz := j.idle l
  have hw := fi.idle fp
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
        · obtain ⟨c, hcall⟩ :=
            Cada.Core.BlockTree.commit_is_call (hi.each q (List.mem_of_getElem? hq)).tree ht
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

end Odo.Refinement.Grant
