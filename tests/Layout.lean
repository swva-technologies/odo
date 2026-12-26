-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Lean

/-!
# The layout of Odo's modules

A unit is a directory for one thing that is specified, and holds up to four files:

| File | Holds |
|---|---|
| `Spec` | types, readable definitions and statements |
| `Impl` | the code that runs |
| `Refinement` | the proof that `Impl` is `Spec`, with its lemmas |
| `Theorems` | everything else that is proved of the unit |

So `Odo/Timer/Impl.lean` is the module `Odo.Timer.Impl`.  A unit of Odo on seLe4n is a
directory of `Odo/System/`.  A long file is a directory of the same name, whose files
the plain file beside it imports.

`place?` reads a module's place from its name.  The module audit and the audit of the
compiled code both use it.
-/

open Lean

namespace Layout

/-- The four files of a unit. -/
inductive Role where
  /-- Types, definitions and statements. -/
  | spec
  /-- The code that runs. -/
  | impl
  /-- The proof that the code is the specification. -/
  | refinement
  /-- The other theorems. -/
  | theorems
  deriving BEq, Repr

/-- The role of a file's name. -/
def Role.ofString? : String → Option Role
  | "Spec" => some .spec
  | "Impl" => some .impl
  | "Refinement" => some .refinement
  | "Theorems" => some .theorems
  | _ => none

/-- The file's name, with its article. -/
def Role.file : Role → String
  | .spec => "a Spec"
  | .impl => "an Impl"
  | .refinement => "a Refinement"
  | .theorems => "a Theorems"

/-- Where a module stands. -/
inductive Place where
  /-- A library's root, which only imports. -/
  | root
  /-- `Odo.Prelude`. -/
  | prelude
  /-- A unit's file, or a part of one. -/
  | unit (role : Role) (isPart : Bool)
  /-- A module in the layout by role, which has not moved into a unit yet. -/
  | unmoved (role : Role)
  deriving BEq, Repr

/-- The modules that have not moved into a unit yet.  This list only shrinks: the audit
refuses a name that is no longer a module, and a new module belongs in a unit. -/
def unmovedModules : List Name := [
  `Odo.System,
  `Odo.Core.Bundle,
  `Odo.Core.Distributor,
  `Odo.Core.Elf,
  `Odo.Core.Manifest,
  `Odo.Core.MemoryMap,
  `Odo.Core.Message,
  `Odo.Core.Power,
  `Odo.Core.Sha256,
  `Odo.Core.VirtioTransport,
  `Odo.Core.Virtqueue,
  `Odo.Refinement.Bundle,
  `Odo.Refinement.Delivery,
  `Odo.Refinement.Distributor,
  `Odo.Refinement.DistributorBanks,
  `Odo.Refinement.DistributorBits,
  `Odo.Refinement.DistributorRegisters,
  `Odo.Refinement.Elf,
  `Odo.Refinement.Grant,
  `Odo.Refinement.KernelLoad,
  `Odo.Refinement.KernelPeek,
  `Odo.Refinement.Manifest,
  `Odo.Refinement.MemoryMap,
  `Odo.Refinement.Message,
  `Odo.Refinement.Power,
  `Odo.Refinement.Sha256,
  `Odo.Refinement.VirtioTransport,
  `Odo.Refinement.Virtqueue,
  `Odo.Spec.Bundle,
  `Odo.Spec.Delivery,
  `Odo.Spec.Distributor,
  `Odo.Spec.Elf,
  `Odo.Spec.Grant,
  `Odo.Spec.GrantReturn,
  `Odo.Spec.GrantSafety,
  `Odo.Spec.KernelLoad,
  `Odo.Spec.Manifest,
  `Odo.Spec.MemoryMap,
  `Odo.Spec.Message,
  `Odo.Spec.Power,
  `Odo.Spec.Sha256,
  `Odo.Spec.VirtioDevice,
  `Odo.Spec.VirtioTransport,
  `Odo.Spec.Virtqueue,
  `Odo.System.Delivery,
  `Odo.System.Grant,
  `Odo.System.Manifest]

/-- The role that a directory of the layout by role stands for.  Those of `Odo.System`
hold definitions and theorems together. -/
def unmovedRole : Name → Role
  | .str (.str _ "Spec") _ => .spec
  | .str (.str _ "Core") _ => .impl
  | .str (.str _ "Refinement") _ => .refinement
  | _ => .theorems

/-- A unit's file from the names below the directory that holds units. -/
def unitFile? : List String → Option Place
  | [unit, file] => if (Role.ofString? unit).isSome then none else
      (Role.ofString? file).map (.unit · false)
  | [unit, file, part] => if (Role.ofString? unit).isSome || (Role.ofString? part).isSome then none
      else (Role.ofString? file).map (.unit · true)
  | _ => none

/-- Where a module of Odo stands, or `none` if it is outside the layout. -/
def place? (module : Name) : Option Place :=
  if unmovedModules.contains module then some (.unmoved (unmovedRole module)) else
  match module.components.map (·.toString) with
  | ["Odo"] | ["Odo", "System"] => some .root
  | ["Odo", "Prelude"] => some .prelude
  | "Odo" :: "System" :: file => unitFile? file
  | "Odo" :: file => unitFile? file
  | _ => none

end Layout
