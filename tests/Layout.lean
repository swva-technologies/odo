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
  deriving BEq, Repr

/-- A unit's file from the names below the directory that holds units. -/
def unitFile? : List String → Option Place
  | [unit, file] => if (Role.ofString? unit).isSome then none else
      (Role.ofString? file).map (.unit · false)
  | [unit, file, part] => if (Role.ofString? unit).isSome || (Role.ofString? part).isSome then none
      else (Role.ofString? file).map (.unit · true)
  | _ => none

/-- Where a module of Odo stands, or `none` if it is outside the layout. -/
def place? (module : Name) : Option Place :=
  match module.components.map (·.toString) with
  | ["Odo"] | ["Odo", "System"] => some .root
  | ["Odo", "Prelude"] => some .prelude
  | "Odo" :: "System" :: file => unitFile? file
  | "Odo" :: file => unitFile? file
  | _ => none

end Layout
