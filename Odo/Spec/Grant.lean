-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude
import Cada.Theorems.Placement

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
-/

namespace Odo.Spec.Grant

open Cada (Block)

/-- What the manifest gives one domain. -/
structure Allotment where
  /-- Its memory: the roots, by increasing address, and the smallest block. -/
  memory : Cada.BlockTree.Config
  /-- How many kernel objects it may have. -/
  ids : Nat
  /-- How many capability slots. -/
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
  /-- Ids neither granted nor promised to an admitted demand. -/
  ids : Nat
  /-- Slots neither granted nor promised. -/
  slots : Nat
  /-- The blocks in use. -/
  grants : List Grant
  /-- What was admitted and is not granted yet, largest first. -/
  pending : List Need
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

namespace Reserve

/-- A domain's reserve before anything is asked of it. -/
def start (a : Allotment) : Except Refusal Reserve :=
  match Cada.BlockTree.start a.memory with
  | .ok tree => .ok ⟨a, tree, a.ids, a.slots, [], []⟩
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

/-- Admits a demand: ids, slots and memory are all checked, and the ids and the
slots are set aside, before the first kernel call. -/
def ask (r : Reserve) (needs : List Need) : Except Refusal Reserve :=
  if r.pending ≠ [] then .error .busy
  else if r.ids < total Need.ids needs then .error .noIds
  else if r.slots < total Need.slots needs then .error .noSlots
  else match Cada.BlockTree.takeAll r.tree (demands (largestFirst needs)) with
    | .error e => .error (refusalOf e)
    | .ok _ => .ok { r with
        ids := r.ids - total Need.ids needs
        slots := r.slots - total Need.slots needs
        pending := largestFirst needs }

/-- The next step in returning block `b`. -/
def giveBack (r : Reserve) (b : Block) : Except Refusal Step :=
  match r.grant? b with
  | none => .error .notGranted
  | some g =>
    if g.revoked = false then .ok (.revoke b)
    else if r.pending ≠ [] then .error .busy
    else .ok (.reset b)

/-- Applies a planned step of the block tree. -/
def advance (r : Reserve) (step : Cada.BlockTree.Step) : Except Refusal Reserve :=
  match r.pending, Cada.BlockTree.commit r.tree step with
  | [], _ => .error .nothingPending
  | _, .error e => .error (refusalOf e)
  | n :: rest, .ok tree => match step with
    | .take b => .ok { r with
        tree, pending := rest, grants := ⟨b, n.ids, n.slots, false⟩ :: r.grants }
    | _ => .ok { r with tree }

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
    | .error e => .error e
    | .ok s => if stepOf s = step then r.advance s else .error .notPlanned

/-- Drops what is left of an admitted demand, and frees what was set aside for it.
The blocks already granted stay so. -/
def giveUp (r : Reserve) : Reserve :=
  { r with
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

/-- What every reserve that can be reached satisfies. -/
structure Invariant (r : Reserve) : Prop where
  /-- The block tree is one of Cada's. -/
  tree : r.tree.Invariant
  /-- Its roots are the domain's. -/
  config : r.tree.config = r.allotment.memory
  /-- What is granted is what is live. -/
  live : r.tree.live.Perm (r.grants.map (·.block))
  /-- No id is lost or made. -/
  ids : r.ids + total Grant.ids r.grants + total Need.ids r.pending = r.allotment.ids
  /-- No slot is lost or made. -/
  slots : r.slots + total Grant.slots r.grants + total Need.slots r.pending = r.allotment.slots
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
