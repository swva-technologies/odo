-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Timer
import tests.WordVectors

/-!
# Timer vectors

Prints inputs of the core's seven functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `count`,
1 is `read`, 2 is `control`, 3 is `remaining`, 4 is `line`, 5 is `armed` and 6 is
`delay`, each with its words in the core's order.
-/

open Odo.Spec.Timer WordVectors

/-- The timer that a control word and a compare value stand for. -/
def timerOf (control compare : UInt64) : Timer :=
  { Timer.reset.writeControl control with compare }

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [0x123456789, 0x1000] do
    if let [system, offset] := w then line 0 w (some (count system offset).toNat)
  for control in ([0, 1, 2, 3] : List UInt64) do
    line 5 [control] (some ((timerOf control 0).delay 0).isSome.toNat)
    for w in around [0x100000050, 0x100000000] do
      if let [compare, now] := w then
        let t := timerOf control compare
        let answers := [now, t.readRemaining now, t.readControl now, compare]
        for (answer, register) in answers.zipIdx do
          line 1 [.ofNat register, control, compare, now] (some answer.toNat)
        line 4 [control, compare, now] (some (t.line now).toNat)
        if control = 1 then line 6 [compare, now] (t.delay now)
  for w in around [0x100000000, 0x80000000] do
    if let [now, value] := w then
      line 2 [value] (some ((Timer.reset.writeControl value).readControl 0 &&& 3).toNat)
      line 3 w (some (Timer.reset.writeRemaining now value).compare.toNat)
