-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Grant.Theorems

/-!
# Worked examples of grants

Two domains, one with 8 MiB and one with 4 MiB, ask for memory, get it, lose a kernel
call half way, give memory back and are refused for every `Refusal` there is.  Each
line is checked when this module is built.
-/

open Odo.Spec.Grant
open Cada (Block)

namespace GrantExamples

/-- 2 MiB. -/
def small : Nat := 21

/-- Domain 0 has 8 MiB at 1 GiB, 10 ids and 20 slots; domain 1 the next 4 MiB.  One id and
one slot of each is its root's. -/
def domains : List Allotment :=
  [⟨⟨small, [⟨0x40000000, 23⟩]⟩, 10, 20⟩, ⟨⟨small, [⟨0x40800000, 22⟩]⟩, 5, 5⟩]

/-- The state after `reqs`, from the start. -/
def after (reqs : List (Nat × Request)) : State := match start domains with
  | .ok s => run s reqs
  | .error _ => []

/-- The answer to the last of `reqs`. -/
def answer (reqs : List (Nat × Request)) (d : Nat) (req : Request) : Reply :=
  (exec (after reqs) d req).2

/-- The 2 MiB block number `i` of domain 0's memory. -/
def block (i : Nat) : Block := ⟨0x40000000 + i * 2 ^ small, small⟩

/-- Domain 0 asks for 2 MiB and 4 MiB; the larger goes first. -/
def asked : List (Nat × Request) := [(0, .ask [⟨21, 1, 2⟩, ⟨22, 3, 4⟩])]

/-- The four kernel calls that serve it. -/
def served : List (Nat × Request) := asked ++
  [(0, .commit (.split ⟨0x40000000, 23⟩)), (0, .commit (.take ⟨0x40000000, 22⟩)),
   (0, .commit (.split ⟨0x40400000, 22⟩)), (0, .commit (.take (block 2)))]

#guard (after []).length = 2
#guard answer asked 0 .next = .step (.split ⟨0x40000000, 23⟩)
#guard answer (served.take 2) 0 .next = .step (.take ⟨0x40000000, 22⟩)
#guard held (after served) 0 = [⟨block 2, 1, 2, false⟩, ⟨⟨0x40000000, 22⟩, 3, 4, false⟩]
#guard ((after served)[0]?.map fun r => (r.ids, r.slots, r.pending)) = some (1, 9, [])

-- The admitted demand can need two splits, so four ids and four slots are set aside with
-- its own, and dividing the blocks takes them without touching what is left.
#guard ((after asked)[0]?.map fun r => (r.splits, r.ids, r.slots)) = some (2, 1, 9)
#guard ((after served)[0]?.map fun r => (r.splits, r.tree.blocks.length)) = some (0, 5)

-- With blocks granted, what still fits is admitted and what does not is refused.
#guard answer served 0 (.ask [⟨21, 1, 1⟩]) = .done
#guard answer served 0 (.ask [⟨21, 1, 1⟩, ⟨21, 1, 1⟩]) = .refused .noMemory
#guard answer served 0 (.ask [⟨22, 1, 1⟩]) = .refused .noMemory

-- A refused call leaves the same step to take, and a stale answer does nothing.
#guard after (asked ++ [(0, .abort (.split ⟨0x40000000, 23⟩))]) = after asked
#guard answer served 0 (.commit (.take (block 2))) = .refused .nothingPending

-- A block goes back by its revoke and then its reset, and is then free again.
#guard answer served 0 (.giveBack (block 2)) = .step (.revoke (block 2))
#guard answer served 0 (.commit (.reset (block 2))) = .refused .notPlanned
#guard answer (served ++ [(0, .commit (.revoke (block 2)))]) 0 (.giveBack (block 2)) =
  .step (.reset (block 2))

/-- Domain 0 returns its 2 MiB block. -/
def returned : List (Nat × Request) :=
  served ++ [(0, .commit (.revoke (block 2))), (0, .commit (.reset (block 2)))]

#guard held (after returned) 0 = [⟨⟨0x40000000, 22⟩, 3, 4, false⟩]
#guard answer returned 0 (.ask [⟨22, 0, 0⟩]) = .done
#guard answer (returned ++ [(0, .ask [⟨22, 0, 0⟩])]) 0 .next = .step (.merge ⟨0x40400000, 22⟩)

-- That demand needs a merge and no split, as its block is larger than any that is free.  So
-- nothing is set aside, and the merge leaves two more ids and slots.
#guard ((after (returned ++ [(0, .ask [⟨22, 0, 0⟩])]))[0]?.map
  fun r => (r.splits, r.ids, r.slots)) = some (0, 2, 11)
#guard ((after (returned ++
  [(0, .ask [⟨22, 0, 0⟩]), (0, .commit (.merge ⟨0x40400000, 22⟩))]))[0]?.map
  fun r => (r.splits, r.ids, r.slots, r.pending.length)) = some (0, 4, 13, 1)

-- So a demand for all the ids that are left is admitted, though the tree has room for a split.
#guard ((after returned)[0]?.map fun r => (r.tree.config.maxNodes, r.tree.nodes)) = some (3, 2)
#guard answer returned 0 (.ask [⟨22, 2, 11⟩]) = .done
#guard answer returned 0 (.ask [⟨22, 3, 11⟩]) = .refused .noIds

-- While that demand waits there is nothing to tidy.  Dropped, it leaves its two halves to
-- join, and once they and those above them are joined domain 0 has its first reserve again.
#guard answer returned 0 .tidy = .step (.merge ⟨0x40400000, 22⟩)
#guard answer (returned ++ [(0, .ask [⟨22, 0, 0⟩])]) 0 .tidy = .refused .busy
#guard ((after returned)[0]?.map fun r => (r.ids, r.slots)) = some (2, 11)
#guard ((after (returned ++ [(0, .commit (.merge ⟨0x40400000, 22⟩))]))[0]?.map
  fun r => (r.ids, r.slots)) = some (4, 13)
#guard (after (served ++ ((after served)[0]?.elim [] Reserve.returnAll).map (0, ·)))[0]? =
  (after [])[0]?

-- Two ids and two slots for each split count: domain 1 has four of each left, and one of
-- its two halves takes one split.
#guard answer [] 1 (.ask [⟨21, 2, 2⟩]) = .done
#guard answer [] 1 (.ask [⟨21, 3, 2⟩]) = .refused .noIds
#guard answer [] 1 (.ask [⟨21, 2, 3⟩]) = .refused .noSlots
#guard answer [] 1 (.ask [⟨22, 4, 4⟩]) = .done

-- Every refusal has a call that gets it.
#guard start [⟨⟨small, [⟨0, 21⟩]⟩, 0, 1⟩] matches .error .noIds
#guard start [⟨⟨small, [⟨0, 21⟩]⟩, 1, 0⟩] matches .error .noSlots
#guard answer [] 0 .tidy = .refused .nothingToMerge
#guard start [⟨⟨small, [⟨0x100000, 21⟩]⟩, 0, 0⟩] matches .error .badAllotment
#guard start [⟨⟨small, [⟨0, 23⟩]⟩, 1, 1⟩, ⟨⟨small, [⟨0x400000, 22⟩]⟩, 1, 1⟩]
  matches .error .overlap
#guard answer [] 2 .next = .refused .noSuchDomain
#guard answer asked 0 (.ask []) = .refused .busy
#guard answer [] 0 (.ask [⟨20, 0, 0⟩]) = .refused .badOrder
#guard answer [] 1 (.ask [⟨22, 0, 0⟩, ⟨21, 0, 0⟩]) = .refused .noMemory
#guard answer [] 1 (.ask [⟨21, 6, 0⟩]) = .refused .noIds
#guard answer [] 1 (.ask [⟨21, 0, 3⟩, ⟨21, 0, 3⟩]) = .refused .noSlots
#guard answer [] 0 .next = .refused .nothingPending
#guard answer served 1 (.giveBack (block 2)) = .refused .notGranted
#guard answer asked 0 (.commit (.split ⟨0x40400000, 22⟩)) = .refused .notPlanned

end GrantExamples
