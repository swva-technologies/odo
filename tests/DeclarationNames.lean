-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Lean

/-!
# Declaration names

Prints the name of every declaration in an `Odo` module, one per line, read
from the compiled modules.  `scripts/check_identifier_naming.py` runs it
(`lake env lean --run`) and judges the names.
-/

open Lean

/-- Entry point: loads `Odo` and `Odo.System` and prints their names. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Odo }, { module := `Odo.System }] {}
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]!.getRoot == `Odo then
      for decl in env.header.moduleData[i]!.constNames do
        IO.println decl
