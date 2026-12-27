-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Cada.Spec.BlockTree

/-!
# Grants: specification

Which domain owns which physical block.  The manifest allots each domain memory,
kernel object ids and capability slots, and nothing is shared: a domain's
`Reserve` is built from its own allotment and only its own requests change it.

A reserve's memory is one of Cada's block trees, over physical addresses, so its
offsets are addresses.  A `Grant` is a block of it in somebody's hands, with the
ids and the slots that go with the block, because every object a holder has is
carved from its blocks and goes when they do.

Every change to memory is one `Step`, and each step is one kernel call that may
be refused:

* `ask` admits a whole demand, or refuses all of it, before any kernel call;
* `next` names the next step towards what was admitted, and `giveBack` the next
  step in returning a block: first its revoke, then its reset;
* `commit` applies a step the kernel accepted, and `abort` reports one that it
  refused, which changes nothing.

`commit` accepts only the step that `next` or `giveBack` would name now, so a
stale or repeated answer does no harm.  A block leaves its holder at the commit
of its reset and not before.

Ids and slots are counted here, not named: a reserve says how many a domain has
left.  Which ones they are is the kernel's to say.

Each block of the tree, divided or not, is an untyped object in the kernel, with an
id and a slot of its own, so each `split` makes two objects and each `merge` ends two.
`ask` counts the splits that its demand can need and sets their ids and slots aside
too, so the kernel has no reason to refuse a step for want of either.  Memory that has
come back stays divided until its blocks are merged: `tidy` names those merges, for
when nothing is waiting.
-/

namespace Odo.Spec.Grant

open Cada (Block)

/-- What the manifest gives one domain. -/
structure Allotment where
  /-- Its memory: the roots, by increasing address, and the smallest block. -/
  memory : Cada.BlockTree.Config
  /-- How many kernel objects it may have, with the untypeds that its memory is. -/
  ids : Nat
  /-- How many capability slots, with those of its untypeds. -/
  slots : Nat
  deriving DecidableEq, Repr

/-- One block wanted, and what goes with it. -/
structure Need where
  /-- Log2 of the block's size. -/
  order : Nat
  /-- The kernel objects that will be carved from it. -/
  ids : Nat
  /-- The capability slots they take. -/
  slots : Nat
  deriving DecidableEq, Repr

/-- A block in a holder's hands. -/
structure Grant where
  /-- The block; its offset is a physical address. -/
  block : Block
  /-- The ids that go with it. -/
  ids : Nat
  /-- The slots that go with it. -/
  slots : Nat
  /-- Whether the kernel has revoked it, so that only its reset is left. -/
  revoked : Bool
  deriving DecidableEq, Repr

/-- What one domain has and what it has left. -/
structure Reserve where
  /-- What it started with. -/
  allotment : Allotment
  /-- Its memory, as divided now. -/
  tree : Cada.BlockTree.State
  /-- Ids that no block of the tree and no grant has, and that nothing admitted was
  promised. -/
  ids : Nat
  /-- Slots, likewise. -/
  slots : Nat
  /-- The blocks in use. -/
  grants : List Grant
  /-- What was admitted and is not granted yet, largest first. -/
  pending : List Need
  /-- How many more splits the admitted demand can need.  Two ids and two slots are set
  aside for each. -/
  splits : Nat
  deriving DecidableEq, Repr

/-- Why a call was refused. -/
inductive Refusal where
  /-- A domain's roots are not aligned, not in order, or below its smallest block. -/
  | badAllotment
  /-- Two domains' roots share a byte. -/
  | overlap
  /-- There is no such domain. -/
  | noSuchDomain
  /-- An admitted demand is not finished. -/
  | busy
  /-- A block smaller than the smallest was asked for. -/
  | badOrder
  /-- The blocks do not fit in what is free. -/
  | noMemory
  /-- Too few ids are left. -/
  | noIds
  /-- Too few slots are left. -/
  | noSlots
  /-- Nothing admitted is waiting. -/
  | nothingPending
  /-- There are no two free halves to join. -/
  | nothingToMerge
  /-- The block is not granted. -/
  | notGranted
  /-- The step is not the one to take now. -/
  | notPlanned
  deriving DecidableEq, Repr

/-- One kernel call. -/
inductive Step where
  /-- Hand out this free block. -/
  | take (b : Block)
  /-- Divide this free block into its halves. -/
  | split (b : Block)
  /-- Join the two free halves of this block, by resetting it. -/
  | merge (b : Block)
  /-- Revoke everything made from this granted block. -/
  | revoke (b : Block)
  /-- Reset this revoked block, so that it is free. -/
  | reset (b : Block)
  deriving DecidableEq, Repr

/-- A call. -/
inductive Request where
  /-- Admit all of this demand, or none of it. -/
  | ask (needs : List Need)
  /-- What is the next step towards the admitted demand? -/
  | next
  /-- What is the next step in returning this block? -/
  | giveBack (b : Block)
  /-- The kernel accepted this step. -/
  | commit (step : Step)
  /-- The kernel refused this step. -/
  | abort (step : Step)
  /-- Drop what is left of the admitted demand. -/
  | giveUp
  /-- Is there a merge to make while nothing is waiting? -/
  | tidy
  deriving DecidableEq, Repr

/-- An answer. -/
inductive Reply where
  /-- Ask the kernel for this. -/
  | step (step : Step)
  /-- Done. -/
  | done
  /-- Refused, and nothing has changed. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- The sum of `f` over a list. -/
def total {α : Type} (f : α → Nat) (l : List α) : Nat := (l.map f).sum

/-- The block tree's refusals, as this module names them. -/
def refusalOf : Cada.BlockTree.Refusal → Refusal
  | .badConfig => .badAllotment
  | .badOrder => .badOrder
  | .exhausted => .noMemory
  | .notFree => .notPlanned
  | .notLive => .notGranted

/-- The block tree's steps, as kernel calls. -/
def stepOf : Cada.BlockTree.Step → Step
  | .take b => .take b
  | .split b => .split b
  | .merge b => .merge b
  | .release b => .reset b

/-- The needs, as the block tree takes demands. -/
def demands (needs : List Need) : List Cada.BlockTree.Demand := needs.map fun n => ⟨0, n.order⟩

/-- The needs with the largest block first, the order that placement is optimal in. -/
def largestFirst (needs : List Need) : List Need :=
  needs.mergeSort fun a b => decide (b.order ≤ a.order)

/-- How many splits it can take to serve the demands from this tree.  It is the exact
number when no merge is needed, and always so when `tidy` has no merge to name.
Otherwise it is every split that the tree still has room for. -/
def splitsFor (tree : Cada.BlockTree.State) (ds : List Cada.BlockTree.Demand) : Nat :=
  match Cada.BlockTree.splits tree ds with
  | .ok n => n
  | .error _ => tree.config.maxNodes - tree.nodes

namespace Reserve

/-- A domain's reserve before anything is asked of it.  Its roots are objects already. -/
def start (a : Allotment) : Except Refusal Reserve :=
  match Cada.BlockTree.start a.memory with
  | .ok tree =>
    if a.ids < a.memory.roots.length then .error .noIds
    else if a.slots < a.memory.roots.length then .error .noSlots
    else .ok ⟨a, tree, a.ids - a.memory.roots.length, a.slots - a.memory.roots.length, [], [], 0⟩
  | .error r => .error (refusalOf r)

/-- The block tree's next step towards the first need that is waiting. -/
def plan (r : Reserve) : Except Refusal Cada.BlockTree.Step :=
  match r.pending with
  | [] => .error .nothingPending
  | n :: _ => match Cada.BlockTree.plan r.tree n.order with
    | .ok step => .ok step
    | .error e => .error (refusalOf e)

/-- The grant of block `b`. -/
def grant? (r : Reserve) (b : Block) : Option Grant := r.grants.find? (·.block = b)

/-- Admits a demand: memory, ids and slots are all checked, and the ids and the slots
are set aside, with those of the blocks it can have to divide, before the first kernel
call. -/
def ask (r : Reserve) (needs : List Need) : Except Refusal Reserve :=
  let splits := splitsFor r.tree (demands (largestFirst needs))
  if r.pending ≠ [] then .error .busy
  else match Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) with
    | .error e => .error (refusalOf e)
    | .ok _ =>
      if r.ids < total Need.ids needs + 2 * splits then .error .noIds
      else if r.slots < total Need.slots needs + 2 * splits then .error .noSlots
      else .ok { r with
        ids := r.ids - (total Need.ids needs + 2 * splits)
        slots := r.slots - (total Need.slots needs + 2 * splits)
        pending := largestFirst needs
        splits }

/-- The next merge to make while nothing is waiting. -/
def tidy (r : Reserve) : Except Refusal Step :=
  if r.pending ≠ [] then .error .busy
  else match Cada.BlockTree.nextMerge r.tree with
    | some b => .ok (.merge b)
    | none => .error .nothingToMerge

/-- The next step in returning block `b`. -/
def giveBack (r : Reserve) (b : Block) : Except Refusal Step :=
  match r.grant? b with
  | none => .error .notGranted
  | some g =>
    if g.revoked = false then .ok (.revoke b)
    else if r.pending ≠ [] then .error .busy
    else .ok (.reset b)

/-- Once nothing is waiting, what was set aside for splits is left again. -/
def settle (r : Reserve) : Reserve :=
  if r.pending = [] then
    { r with ids := r.ids + 2 * r.splits, slots := r.slots + 2 * r.splits, splits := 0 }
  else r

/-- Applies a planned step of the block tree.  A split uses two of the ids and slots that
were set aside, and a merge sets the two it ends aside again. -/
def advance (r : Reserve) (step : Cada.BlockTree.Step) : Except Refusal Reserve :=
  match r.pending, Cada.BlockTree.commit r.tree step with
  | [], _ => .error .nothingPending
  | _, .error e => .error (refusalOf e)
  | n :: rest, .ok tree => match step with
    | .take b => .ok (settle { r with
        tree, pending := rest, grants := ⟨b, n.ids, n.slots, false⟩ :: r.grants })
    | .split _ => .ok { r with tree, splits := r.splits - 1 }
    | .merge _ => .ok { r with tree, splits := r.splits + 1 }
    | .release _ => .error .notPlanned

/-- Joins the two free halves of block `b` while nothing is waiting. -/
def join (r : Reserve) (b : Block) : Except Refusal Reserve :=
  match Cada.BlockTree.commit r.tree (.merge b) with
  | .error e => .error (refusalOf e)
  | .ok tree => .ok { r with tree, ids := r.ids + 2, slots := r.slots + 2 }

/-- Records that the kernel revoked block `b`. -/
def markRevoked (r : Reserve) (b : Block) : Reserve :=
  { r with grants := r.grants.map fun g => if g.block = b then { g with revoked := true } else g }

/-- Frees block `b`, whose grant is `g`, with its ids and its slots. -/
def recover (r : Reserve) (b : Block) (g : Grant) : Except Refusal Reserve :=
  match Cada.BlockTree.release r.tree b with
  | .error e => .error (refusalOf e)
  | .ok tree => .ok { r with
      tree
      ids := r.ids + g.ids
      slots := r.slots + g.slots
      grants := r.grants.eraseP (·.block = b) }

/-- Applies a step the kernel accepted, if it is the step to take now. -/
def commit (r : Reserve) (step : Step) : Except Refusal Reserve :=
  match step with
  | .revoke b => match r.giveBack b with
    | .error e => .error e
    | .ok s => if s = .revoke b then .ok (r.markRevoked b) else .error .notPlanned
  | .reset b => match r.giveBack b, r.grant? b with
    | .ok s, some g => if s = .reset b then r.recover b g else .error .notPlanned
    | .error e, _ => .error e
    | _, none => .error .notGranted
  | step => match r.plan with
    | .ok s => if stepOf s = step then r.advance s else .error .notPlanned
    | .error e => match step, r.tidy with
      | .merge b, .ok s => if s = .merge b then r.join b else .error .notPlanned
      | _, _ => .error e

/-- Drops what is left of an admitted demand, and frees what was set aside for it.
The blocks already granted stay so. -/
def giveUp (r : Reserve) : Reserve :=
  settle { r with
    ids := r.ids + total Need.ids r.pending
    slots := r.slots + total Need.slots r.pending
    pending := [] }

/-- One call on one domain's reserve. -/
def exec (r : Reserve) : Request → Reserve × Reply
  | .ask needs => match r.ask needs with
    | .ok r' => (r', .done)
    | .error e => (r, .refused e)
  | .next => match r.plan with
    | .ok s => (r, .step (stepOf s))
    | .error e => (r, .refused e)
  | .giveBack b => match r.giveBack b with
    | .ok s => (r, .step s)
    | .error e => (r, .refused e)
  | .commit step => match r.commit step with
    | .ok r' => (r', .done)
    | .error e => (r, .refused e)
  | .abort _ => (r, .done)
  | .giveUp => (r.giveUp, .done)
  | .tidy => match r.tidy with
    | .ok s => (r, .step s)
    | .error e => (r, .refused e)

/-- What every reserve that can be reached satisfies. -/
structure Invariant (r : Reserve) : Prop where
  /-- The block tree is one of Cada's. -/
  tree : r.tree.Invariant
  /-- Its roots are the domain's. -/
  config : r.tree.config = r.allotment.memory
  /-- What is granted is what is live. -/
  live : r.tree.live.Perm (r.grants.map (·.block))
  /-- No id is lost or made: each block of the tree has one. -/
  ids : r.tree.blocks.length + total Grant.ids r.grants + total Need.ids r.pending +
    2 * r.splits + r.ids = r.allotment.ids
  /-- No slot is lost or made. -/
  slots : r.tree.blocks.length + total Grant.slots r.grants + total Need.slots r.pending +
    2 * r.splits + r.slots = r.allotment.slots
  /-- What is set aside covers every split that what was admitted can need. -/
  enough : Cada.BlockTree.splits r.tree (demands r.pending) = .ok r.splits ∨
    r.pending ≠ [] ∧ r.splits + r.tree.nodes = r.tree.config.maxNodes
  /-- What was admitted fits. -/
  fits : ∃ x, Cada.BlockTree.takeAll r.tree (demands r.pending) = .ok x

end Reserve

/-- Every domain's reserve; a domain is named by its position. -/
abbrev State := List Reserve

/-- Every root of every domain. -/
def roots (domains : List Allotment) : List Block := domains.flatMap (·.memory.roots)

/-- Starts each domain's reserve. -/
def startAll : List Allotment → Except Refusal State
  | [] => .ok []
  | a :: rest => match Reserve.start a, startAll rest with
    | .ok r, .ok s => .ok (r :: s)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Every domain's reserve before anything is asked, if no two share memory. -/
def start (domains : List Allotment) : Except Refusal State :=
  if (roots domains).Pairwise Block.Disjoint then startAll domains else .error .overlap

/-- One call by domain `d`. -/
def exec (s : State) (d : Nat) (req : Request) : State × Reply :=
  match s[d]? with
  | none => (s, .refused .noSuchDomain)
  | some r => (s.set d (r.exec req).1, (r.exec req).2)

/-- Any calls by any domains, in order. -/
def run (s : State) (reqs : List (Nat × Request)) : State :=
  reqs.foldl (fun s x => (exec s x.1 x.2).1) s

/-- What domain `d` holds. -/
def held (s : State) (d : Nat) : List Grant := match s[d]? with
  | some r => r.grants
  | none => []

end Odo.Spec.Grant

namespace Odo.Spec.Grant

open Cada (Block)

/-! ## Every domain -/

/-- What every state that can be reached satisfies. -/
structure Invariant (s : State) : Prop where
  /-- Each domain's reserve is sound. -/
  each : ∀ r ∈ s, r.Invariant
  /-- No two roots, of one domain or of two, share a byte. -/
  apart : (roots (s.map (·.allotment))).Pairwise Block.Disjoint

end Odo.Spec.Grant

namespace Odo.Spec.Grant

open Cada (Block)

/-! ## A block is held until its reset -/

namespace Reserve

/-- Somebody holds block `b`. -/
def Holds (r : Reserve) (b : Block) : Prop := ∃ g ∈ r.grants, g.block = b

/-- Somebody holds block `b`, and the kernel has revoked it. -/
def Revoked (r : Reserve) (b : Block) : Prop := ∃ g ∈ r.grants, g.block = b ∧ g.revoked = true

end Reserve

/-! ## Returning everything -/

namespace Reserve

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

end Reserve

end Odo.Spec.Grant
