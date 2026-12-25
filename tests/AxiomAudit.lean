-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Lean
import Cada
import Odo
import Odo.System

/-!
# Axiom audit

Building this module runs the audit: for every declaration in an `Odo.*`
module, and in Cada's library, it asks Lean's own `CollectAxioms` which axioms the declaration
depends on, and fails the build unless every one is among Lean's three
standard axioms.  That covers `sorry` (`sorryAx`), a stray `axiom`
declaration, and `native_decide` (`Lean.ofReduceBool`, which would add the
compiler to the trusted base).  It reads the elaborated environment, not
source text, so no comment or docstring can affect it.
-/

open Lean Elab Command

/-- The libraries audited: Odo's, and Cada's proved allocators. -/
def auditedLibraries : List Name := [`Odo, `Cada]

/-- The axioms an audited proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut violations : Array String := #[]
  let mut audited : NameMap Nat := {}
  -- Kept from one declaration to the next, so each constant is visited once.  An
  -- axiom is reported for the first declaration found to rest on it.
  let mut reached : CollectAxioms.State := {}
  for i in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    let library := modName.getRoot
    unless auditedLibraries.contains library do continue
    for decl in env.header.moduleData[i]!.constNames do
      audited := audited.insert library (audited.getD library 0 + 1)
      if let some (.axiomInfo _) := env.find? decl then
        violations := violations.push s!"{decl} is an axiom declaration"
      let before := reached.axioms.size
      reached := ((CollectAxioms.collect decl).run env).run reached |>.2
      for ax in reached.axioms[before:] do
        unless allowedAxioms.contains ax do
          violations := violations.push s!"{decl} depends on {ax}"
  for library in auditedLibraries do
    unless audited.contains library do
      throwError "axiom audit found no {library} declarations: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"axiom audit failed:\n{"\n".intercalate violations.toList}"
  let counts := auditedLibraries.map fun library => s!"{audited.getD library 0} {library}"
  logInfo m!"axiom audit: {" and ".intercalate counts} declarations, only standard axioms"
