-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Message
import tests.WordVectors

/-!
# Message vectors

Prints frames and the kind of message the specification reads from each, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`pack`, of a kind and a detail; function 1 is `kind`, of the message-info word
and the four words; function 2 is `detail`, of a first word.
-/

open Odo.Spec.Message WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let messages : List Message :=
    [.access 0x9000000 .byte true 0xff, .access 0x9000000 .half true 0xffff,
      .access 0x9000000 .word true 0xffffffff, .access 0x9000000 .double true 0xffffffffffffffff,
      .access 0x9000004 .word false 0, .power 0x84000003 1 0x40000000 7, .done 0x1234,
      .refused .misaligned, .refused .notFound, .trace 1 2 3 4]
  for m in messages do
    let f := encode m
    line 0 [UInt64.ofNat m.kind, UInt64.ofNat m.detail] (some f.first.toNat)
    for w in around [f.info, f.first, f.second, f.third, f.fourth] do
      if let [info, first, second, third, fourth] := w then
        line 1 w ((decode ⟨info, first, second, third, fourth⟩).map Message.kind)
        line 2 [first] (some (first.toNat / 2 ^ 32))
