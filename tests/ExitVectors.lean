-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Exit

/-!
# Exit vectors

Prints syndromes, whether the VM is debugged, and what the specification says
of the exit, one per line, for `rust/odo-core-image`.  This file does not import
the core.

A line is five decimal numbers: the syndrome, 1 if debugged, the kind as its
position in `Kind`, 1 if the monitor answers, and the advance.  The inputs are
every exception class with chosen bits around it, and every single-bit change
of three syndromes.
-/

open Odo.Spec.Exit

/-- Every input. -/
def syndromes : List UInt64 :=
  let bits : List UInt64 := [0, 0x2000000, 0x3c08006, 0xffffffff03ffffff, 0xffffffff01ffffff]
  let bases : List UInt64 := [0x93c08006, 0x5e000000, 0xf2000800]
  (List.range 64).flatMap (fun c => bits.map (· ||| UInt64.ofNat c <<< 26)) ++
    (List.range 64).flatMap fun i => bases.map (· ^^^ ((1 : UInt64) <<< UInt64.ofNat i))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for esr in syndromes do
    for debugged in [false, true] do
      let k := kindOf debugged esr
      let answer := [k.ctorIdx, if k.handler = .monitor then 1 else 0, advance esr]
      IO.println (" ".intercalate ((esr.toNat :: debugged.toNat :: answer).map toString))
