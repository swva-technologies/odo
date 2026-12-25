-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
import Odo.Refinement.Grant
import SeLe4n.Model.Object.Types

/-!
# Granted blocks are disjoint untypeds

One statement about two libraries: Cada's theorem that live blocks share no byte,
and seLe4n's record of an untyped region.  The conclusion of each theorem here is
the one of seLe4n's own `untypedRegionsDisjoint`.

* `grantedUntypeds_disjoint`: after any calls by any domains, untypeds that cover two
  granted blocks have disjoint regions, whoever holds the blocks.
* `runningUntypeds_disjoint`: the same for the blocks in the memory of the compiled
  block trees of two domains.
* `treeUntypeds_disjoint`: the same within the memory of one compiled tree, for any
  sequence of its calls, whether or not Odo's grants could make them.

That the untypeds the kernel holds do cover the granted blocks is the premise
`Covers`.  The boot plan has to show it (MM3.4 of the memory plan).
-/

namespace Odo.System

open Odo.Spec.Grant
open Cada (Block)
open Cada.Core.BlockTree (Call Roots configIn)
open SeLe4n.Model (UntypedObject)

/-- The untyped's region is the block. -/
structure Covers (u : UntypedObject) (b : Block) : Prop where
  /-- It starts where the block does. -/
  base : u.regionBase.val = b.offset
  /-- It is as long as the block. -/
  size : u.regionSize = 2 ^ b.order

/-- Untypeds over blocks that share no byte have regions that share none. -/
theorem Covers.disjoint {u v : UntypedObject} {a b : Block} (hu : Covers u a) (hv : Covers v b)
    (h : a.Disjoint b) : u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val := by
  rw [hu.base, hu.size, hv.base, hv.size]; exact h

/-- **Two granted blocks are two disjoint untypeds.**  Start the domains' reserves and
let any domains make any calls.  Untypeds that cover two of the granted blocks have
disjoint regions, whether two domains hold the blocks or one does. -/
theorem grantedUntypeds_disjoint {domains : List Allotment} {s : State}
    (h : start domains = .ok s) (reqs : List (Nat × Request)) {d e i j : Nat} {a b : Grant}
    (ha : (held (run s reqs) d)[i]? = some a) (hb : (held (run s reqs) e)[j]? = some b)
    (hne : d ≠ e ∨ i ≠ j) {u v : UntypedObject} (hu : Covers u a.block) (hv : Covers v b.block) :
    u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val :=
  hu.disjoint hv (grants_disjoint h reqs ha hb hne)

/-- A compiled block tree, started on the configuration written in `memory`, after
the calls `calls`. -/
structure Running {words : UInt64} (smallest count : UInt64) (memory : Roots words)
    (calls : List Call) (tree : Cada.Core.BlockTree.BlockTree) : Prop where
  /-- The start was accepted. -/
  accepted : (Cada.Core.BlockTree.start smallest count words memory).read 0 = 0
  /-- The tree is what the calls made of what the start left. -/
  after : ∃ p : Cada.Core.BlockTree.BlockTree,
    p.mem = Cada.Core.BlockTree.start smallest count words memory ∧ calls.foldl Call.run p = tree

/-- The compiled tree keeps the invariant of Cada's specification, and its roots. -/
theorem Running.invariant {words smallest count : UInt64} {memory : Roots words}
    {calls : List Call} {tree : Cada.Core.BlockTree.BlockTree}
    (h : Running smallest count memory calls tree) :
    tree.state.Invariant ∧ tree.state.config = configIn memory.mem smallest count := by
  obtain ⟨p, hp, rfl⟩ := h.after
  obtain ⟨q, hq, hs⟩ :=
    (Cada.Core.BlockTree.start_eq smallest count words memory).2 h.accepted
  obtain rfl : p = q := by
    cases p; cases q; simp only at hp hq; subst hp; subst hq; rfl
  obtain ⟨h1, h2, -⟩ := Cada.BlockTree.start_spec hs
  rw [Cada.Core.BlockTree.run_eq, ← h2]
  clear h2 hs hp hq h
  generalize p.state = s at h1
  induction calls generalizing s with
  | nil => exact ⟨h1, rfl⟩
  | cons c calls ih =>
    obtain ⟨g1, g2⟩ := Cada.BlockTree.exec_invariant h1 c.request
    exact ⟨(ih _ g1).1, (ih _ g1).2.trans g2⟩

/-- Untypeds that cover two live blocks of one compiled tree have disjoint regions,
after any calls, valid or not. -/
theorem treeUntypeds_disjoint {words smallest count : UInt64} {memory : Roots words}
    {calls : List Call} {tree : Cada.Core.BlockTree.BlockTree}
    (h : Running smallest count memory calls tree) {i j : Nat} {a b : Block}
    (ha : tree.state.live[i]? = some a) (hb : tree.state.live[j]? = some b) (hne : i ≠ j)
    {u v : UntypedObject} (hu : Covers u a) (hv : Covers v b) :
    u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val := by
  refine hu.disjoint hv ?_
  have hp := List.pairwise_iff_getElem.mp (Cada.BlockTree.live_pairwise h.invariant.1)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp i j hi hj hlt
  · exact (hp j i hj hi hlt).symm

/-- **The code that runs keeps two domains apart.**  Two compiled trees are started on
the allotments of two different domains that `start` accepts together.  After any
calls of either, valid or not, untypeds that cover a live block of one and a live
block of the other have disjoint regions. -/
theorem runningUntypeds_disjoint {domains : List Allotment} {s : State}
    (h : start domains = .ok s) {d e : Nat} (hne : d ≠ e) {x y : Allotment}
    (hx : domains[d]? = some x) (hy : domains[e]? = some y)
    {words₁ smallest₁ count₁ : UInt64} {memory₁ : Roots words₁} {calls₁ : List Call}
    {tree₁ : Cada.Core.BlockTree.BlockTree} (h₁ : Running smallest₁ count₁ memory₁ calls₁ tree₁)
    (c₁ : configIn memory₁.mem smallest₁ count₁ = x.memory)
    {words₂ smallest₂ count₂ : UInt64} {memory₂ : Roots words₂} {calls₂ : List Call}
    {tree₂ : Cada.Core.BlockTree.BlockTree} (h₂ : Running smallest₂ count₂ memory₂ calls₂ tree₂)
    (c₂ : configIn memory₂.mem smallest₂ count₂ = y.memory)
    {a b : Block} (ha : a ∈ tree₁.state.live) (hb : b ∈ tree₂.state.live)
    {u v : UntypedObject} (hu : Covers u a) (hv : Covers v b) :
    u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val := by
  refine hu.disjoint hv ?_
  obtain ⟨hs, hd, -⟩ := start_spec h
  have la := (Cada.BlockTree.live_geometry h₁.invariant.1 ha).2.1
  have lb := (Cada.BlockTree.live_geometry h₂.invariant.1 hb).2.1
  rw [h₁.invariant.2, c₁] at la
  rw [h₂.invariant.2, c₂] at lb
  rw [← hd, List.getElem?_map] at hx hy
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hy
  refine hs.across hne hr hq ?_ ?_
  · rw [(hs.each r (List.mem_of_getElem? hr)).config]; exact la
  · rw [(hs.each q (List.mem_of_getElem? hq)).config]; exact lb

end Odo.System
