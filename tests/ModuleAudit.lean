-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Lean
import Odo
import Odo.System
import tests.Layout

/-!
# Module audit

Elaborating this file runs the audit over the import graph Lean recorded in
the compiled modules:

* **Confinement.**  No `Odo` module outside `Odo.System` reaches a `SeLe4n`
  module, directly or through other modules.
* **Layout.**  Every module is a file of a unit, as `tests/Layout.lean` describes, or
  is on its list of modules that have not moved yet.  A plain file beside a directory
  of the same name, and a library's root, declare nothing.
* **Imports.**  `Spec` imports only `Spec`; `Impl` and `Refinement` import `Spec`,
  `Impl` and `Refinement`; only `Theorems` and the roots import `Theorems`.  Every
  file may import the prelude.  A unit imports no module that has not moved yet, and
  those keep the order of their old layers among themselves.
* **Specifications.**  No specification reaches a core, directly or through other modules,
  so none is written in terms of the code it specifies, and the vectors a specification
  prints do not depend on the core they are replayed against.
* **Libraries.**  A module imports only Odo, Lean's `Init` and `Std`, Cada's
  proved allocators (the library `Cada`, not the others in its package),
  Lean-gz's proved decoder (the library `LeanGz`, likewise) and seLe4n.  A `Spec`
  may import only what Cada and Lean-gz specify (`Cada.Spec`, `LeanGz.Spec`), not
  their code or their proofs.
* **Coverage.**  Every file under `Odo/` is a module this audit loaded.  An
  unimported module would otherwise escape this audit and the axiom audit.

Tier 1 runs it with `lake lean`, which always elaborates the file: a cached
build would not notice a new, unimported file.
-/

open Lean Elab Command Layout

/-- The libraries an `Odo` module may import, by the root of a module's name. -/
def allowedLibraries : List Name := [`Odo, `Init, `Std, `Cada, `LeanGz, `SeLe4n]

/-- The module a source path names (`Odo/Timer/Spec.lean` is `Odo.Timer.Spec`). -/
def moduleOfPath (path : System.FilePath) : Name :=
  (path.withExtension "").components.foldl (fun n c => .str n c) .anonymous

/-- Whether a file of one role may import a file of another. -/
def mayImport : Role → Role → Bool
  | .spec, .spec => true
  | .spec, _ => false
  | .impl, .theorems | .refinement, .theorems => false
  | .impl, _ | .refinement, _ | .theorems, _ => true

/-- The layers of the layout by role, lowest first. -/
def oldLayer : Role → Nat
  | .spec => 1
  | .impl => 2
  | .refinement => 3
  | .theorems => 4

/-- Why a module at one place may not import a module of Odo at another, if it may not. -/
def refusedImport? : Place → Place → Option String
  | .root, _ => none
  | _, .prelude => none
  | _, .root => some "a library's root"
  | .prelude, _ => some "which is not the prelude"
  | .unit _ _, .unmoved _ => some "which is not in a unit yet"
  | .unit r _, .unit s _ =>
    if mayImport r s then none else some s!"which {r.file} may not import"
  | .unmoved r, .unmoved s => if oldLayer s ≤ oldLayer r then none else some "from a higher layer"
  | .unmoved .impl, .unit s _ =>
    if mayImport .impl s then none else some "which holds theorems"
  | .unmoved _, .unit _ _ => none

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  -- Modules are listed after everything they import, so one pass computes
  -- which of them reach the kernel.
  let mut reachesKernel : NameSet := {}
  let mut reachesCore : NameSet := {}
  let mut audited : Nat := 0
  for i in [0:names.size] do
    let name := names[i]!
    let imports := env.header.moduleData[i]!.imports.map (·.module)
    if name.getRoot == `SeLe4n || imports.any reachesKernel.contains then
      reachesKernel := reachesKernel.insert name
    if imports.any reachesCore.contains ||
        (place? name matches some (.unit .impl _) | some (.unmoved .impl)) then
      reachesCore := reachesCore.insert name
    unless name.getRoot == `Odo do continue
    audited := audited + 1
    let some place := place? name
      | violations := violations.push s!"{name}: outside the layout"
        continue
    if reachesKernel.contains name && !(`Odo.System).isPrefixOf name then
      violations := violations.push s!"{name}: reaches seLe4n outside Odo.System"
    let hasParts := (place matches .unit _ _) && names.any fun n => n != name && name.isPrefixOf n
    if (place == .root || hasParts) && !env.header.moduleData[i]!.constNames.isEmpty then
      violations := violations.push s!"{name}: declares something, and may only import"
    let isSpec := match place with
      | .prelude | .unit .spec _ | .unmoved .spec => true
      | _ => false
    if isSpec && reachesCore.contains name then
      violations := violations.push s!"{name}: a specification that reaches a core"
    let isUnitSpec := match place with
      | .unit .spec _ => true
      | _ => false
    for imp in imports do
      unless allowedLibraries.contains imp.getRoot do
        violations := violations.push s!"{name}: imports {imp}, of a library Odo may not use"
      if (isSpec && imp.getRoot == `LeanGz && !(`LeanGz.Spec).isPrefixOf imp) ||
          (isUnitSpec && imp.getRoot == `Cada && !(`Cada.Spec).isPrefixOf imp) then
        violations := violations.push s!"{name}: imports {imp}, which is not a specification"
      if imp.getRoot == `Odo then
        match place? imp with
        | some other =>
          if let some why := refusedImport? place other then
            violations := violations.push s!"{name}: imports {imp}, {why}"
        | none => violations := violations.push s!"{name}: imports {imp}, outside the layout"
  for name in unmovedModules do
    unless names.contains name do
      violations := violations.push s!"{name}: listed as not moved, and is no module"
  unless reachesKernel.contains `Odo.System do
    violations := violations.push "Odo.System does not reach seLe4n: the kernel test read nothing"
  let files := (← System.FilePath.walkDir "Odo").filter (·.extension == some "lean")
  if files.isEmpty then
    violations := violations.push "no Lean files found under Odo/"
  for file in files do
    unless names.contains (moduleOfPath file) do
      violations := violations.push s!"{file}: not imported from Odo.lean or Odo/System.lean"
  unless violations.isEmpty do
    throwError m!"module audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"module audit: {audited} Odo modules, {unmovedModules.length} not in a unit yet, \
    only Odo.System reaches seLe4n"
