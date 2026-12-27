-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Cada.Refinement.Division
import Odo.Grant.Spec

/-!
# Grants on the block tree that runs

`splitsFor_runs` says that `ask`'s count of splits is what Cada's compiled `splits`,
`divided` and `most_divided` answer.  `tree_runs`, among the theorems, says that Cada's
compiled tree can hold the memory of a domain's reserve.
-/

namespace Odo.Refinement.Grant

open Odo.Spec.Grant
open Cada (Block)
open Cada.Core.BlockTree (Call Roots configIn)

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
