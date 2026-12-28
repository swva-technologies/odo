-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
import Odo.Socket.Spec

/-!
# Whole socket vectors

Prints packets and what becomes of them, for `rust/odo-core-image`, which asks the whole Rust face of the
core.  This file does not import the core.  Every line is the place of the machine that sent the
packet, a word whose bit `j` says that it reaches machine `j`, how many bytes there are to read and to write, how
much data goes on, the six words of the header, 0 to refuse it, 1 to drop it, 2 to reset it or 3 more than
its receiver, and the six words of the header that somebody then gets, or zeros.
-/

open Odo.Spec.Socket Odo.Spec.VirtioDevice

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for own in [0, 1, 31] do
    for set in [0, 2, 2 ^ 31 + 5, 2 ^ 64 - 1] do
      for operation in List.range 9 do
        for (type, length, room) in [(1, 0, 0), (1, 300, 300), (1, 300, 299), (2, 0, 0)] do
          for destination in [2, 3, 4, 34, 66, 67] do
            for source in [address own, address own + 1] do
              for writable in if operation = 5 then [0, 1] else [0] do
                let header := encode 8 source ++ encode 8 destination ++ encode 4 1025 ++ encode 4 80 ++
                  encode 4 length ++ encode 2 type ++ encode 2 operation ++ encode 4 0xfffffff7 ++
                  encode 4 262144 ++ encode 4 (length + own)
                let readable := socketHeader + room
                let reach := fun j => set.testBit j
                let action := action reach own header readable writable
                let code := match action with
                  | .refuse => 0
                  | .drop => 1
                  | .reset => 2
                  | .pass receiver => receiver + 3
                let after := ((delivered reach own header readable writable 77).map (·.2)).getD []
                let words := fun bytes => (List.range 6).map fun k => number bytes (8 * k) 8
                IO.println (" ".intercalate (([own, set, readable, writable, 77] ++ words header ++
                  code :: words after).map toString))
