-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Cada.Block.Spec
import SeLe4n.Model.Object.Types

/-!
# Untypeds that cover blocks: specification
-/

namespace Odo.System

open Cada (Block)
open SeLe4n.Model (UntypedObject)

/-- The untyped's region is the block. -/
structure Covers (u : UntypedObject) (b : Block) : Prop where
  /-- It starts where the block does. -/
  base : u.regionBase.val = b.offset
  /-- It is as long as the block. -/
  size : u.regionSize = 2 ^ b.order

end Odo.System
