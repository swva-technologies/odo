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
# Axiom audit

Building this module runs the audit: for every declaration in an `Odo.*`
module it asks Lean's own `collectAxioms` which axioms the declaration
depends on, and fails the build unless every one is among Lean's three
standard axioms.  That covers `sorry` (`sorryAx`), a stray `axiom`
declaration, and `native_decide` (`Lean.ofReduceBool`, which would add the
compiler to the trusted base).  It reads the elaborated environment, not
source text, so no comment or docstring can affect it.
-/

open Lean Elab Command

/-- The axioms an Odo proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut violations : Array String := #[]
  let mut audited := 0
  for i in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless modName.getRoot == `Odo do continue
    for decl in env.header.moduleData[i]!.constNames do
      audited := audited + 1
      if let some (.axiomInfo _) := env.find? decl then
        violations := violations.push s!"{decl} is an axiom declaration"
      for ax in ← collectAxioms decl do
        unless allowedAxioms.contains ax do
          violations := violations.push s!"{decl} depends on {ax}"
  if audited = 0 then
    throwError "axiom audit found no Odo declarations: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"axiom audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"axiom audit: {audited} Odo declarations, only standard axioms"
