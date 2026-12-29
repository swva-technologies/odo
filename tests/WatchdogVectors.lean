-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Watchdog.Spec
import tests.WordVectors

/-!
# Watchdog vectors

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `passLast`, 1 is
`passStatus`, 2 is `writeStatus`, 3 is `writeTicks`, 4 is `writeLast`, 5 is `read` and 6 is
`quiet`.
-/

open Odo.Spec.Watchdog WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for bits in List.range 8 do
    let on := bits % 2 = 1
    let warns := bits / 2 % 2 = 1
    let hung := bits / 4 = 1
    let word := UInt64.ofNat bits
    for ticks in [0, 1, 100, 2 ^ 32 - 1] do
      for last in [0, 1, 1000, 2 ^ 32 + 7, 2 ^ 62, 2 ^ 64 - 1] do
        for now in [0, last - 1, last, last + 1, last + ticks, last + ticks + 1, last + ticks + 2,
            last + 2 ^ 40, 2 ^ 63 - 1] do
          if now < 2 ^ 63 then
            let s := pass ⟨on, warns, hung, ticks, last⟩ now
            let before := [word, .ofNat ticks, .ofNat last, .ofNat now]
            line 0 before (some s.last)
            line 1 before (some (read s control now))
            let word := UInt64.ofNat (read s control now)
            line 6 [word, .ofNat s.last, .ofNat now] (some ((quiet s now).getD (2 ^ 64 - 1)))
            if now ∈ [last, last + 1, last + 2 ^ 40] then
              for value in [0, 1, 0xffffffff, 2 ^ 32 + 6] do
                for register in [0, 4, 8, 0x10, 0x14, 0xfcc, 0x1000, 0x1008, 2 ^ 32, 2 ^ 63 + 8] do
                  let next := write s register value now
                  let r := UInt64.ofNat register
                  let v := UInt64.ofNat value
                  line 2 [r, v, word]
                    (some (next.on.toNat + 2 * next.warns.toNat + 4 * next.hung.toNat))
                  line 3 [r, v, .ofNat ticks] (some next.ticks)
                  line 4 [r, v, word, .ofNat ticks, .ofNat s.last, .ofNat now] (some next.last)
    -- Every register, those beside them, and those with one bit more.
    let near := [0, 0xfc0, 0x1000, 0x1fc0].flatMap fun first => (List.range 0x41).map (first + ·)
    for register in near ++ (List.range 64).map (2 ^ ·) do
      let s : State := ⟨on, warns, hung, 77, 2 ^ 64 - 2 ^ 33 + 5⟩
      line 5 [.ofNat register, word, 77, .ofNat s.last] (some (read s register 0))
