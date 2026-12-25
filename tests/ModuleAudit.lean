-- SPDX-License-Identifier: GPL-3.0-or-later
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

/-!
# Module audit

Elaborating this file runs the audit over the import graph Lean recorded in
the compiled modules:

* **Confinement.**  No `Odo` module outside `Odo.System` reaches a `SeLe4n`
  module, directly or through other modules.
* **Layering.**  `Prelude`, `Spec`, `Core`, `Refinement`,
  `System`: a module imports only its own layer or a lower one, so a
  specification cannot be written in terms of the code it specifies.  A
  module in no known layer is refused.
* **Libraries.**  A module imports only Odo, Lean's `Init` and `Std`, Cada's
  proved allocators (the library `Cada`, not the others in its package),
  Lean-gz's proved decoder (the library `LeanGz`, likewise) and seLe4n.  A
  specification may import only what Lean-gz specifies (`LeanGz.Spec`), not its
  code or its proofs.
* **Coverage.**  Every file under `Odo/` is a module this audit loaded.  An
  unimported module would otherwise escape this audit and the axiom audit.

Tier 1 runs it with `lake lean`, which always elaborates the file: a cached
build would not notice a new, unimported file.
-/

open Lean Elab Command

/-- The layer of an `Odo` module, or `none` for a module in no known layer.
The library root `Odo` is an umbrella over everything below `Odo.System`. -/
def moduleLayer? : Name → Option Nat
  | `Odo => some 4
  | n => match n.components with
    | `Odo :: `Prelude :: _ => some 0
    | `Odo :: `Spec :: _ => some 1
    | `Odo :: `Core :: _ => some 2
    | `Odo :: `Refinement :: _ => some 3
    | `Odo :: `System :: _ => some 5
    | _ => none

/-- The libraries an `Odo` module may import, by the root of a module's name. -/
def allowedLibraries : List Name := [`Odo, `Init, `Std, `Cada, `LeanGz, `SeLe4n]

/-- The module a source path names (`Odo/Spec/X.lean` is `Odo.Spec.X`). -/
def moduleOfPath (path : System.FilePath) : Name :=
  (path.withExtension "").components.foldl (fun n c => .str n c) .anonymous

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  -- Modules are listed after everything they import, so one pass computes
  -- which of them reach the kernel.
  let mut reachesKernel : NameSet := {}
  let mut audited : Nat := 0
  for i in [0:names.size] do
    let name := names[i]!
    let imports := env.header.moduleData[i]!.imports.map (·.module)
    if name.getRoot == `SeLe4n || imports.any reachesKernel.contains then
      reachesKernel := reachesKernel.insert name
    unless name.getRoot == `Odo do continue
    audited := audited + 1
    let some layer := moduleLayer? name
      | violations := violations.push s!"{name}: in no known layer"
        continue
    if reachesKernel.contains name && !(`Odo.System).isPrefixOf name then
      violations := violations.push s!"{name}: reaches seLe4n outside Odo.System"
    for imp in imports do
      unless allowedLibraries.contains imp.getRoot do
        violations := violations.push s!"{name}: imports {imp}, of a library Odo may not use"
      if layer ≤ 1 && imp.getRoot == `LeanGz && !(`LeanGz.Spec).isPrefixOf imp then
        violations := violations.push s!"{name}: imports {imp}, which is not a specification"
      if imp.getRoot == `Odo then
        match moduleLayer? imp with
        | some l =>
          if l > layer then
            violations := violations.push s!"{name}: imports {imp} from a higher layer"
        | none => violations := violations.push s!"{name}: imports {imp}, in no known layer"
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
  logInfo m!"module audit: {audited} Odo modules, only Odo.System reaches seLe4n"
