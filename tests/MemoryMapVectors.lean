-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.MemoryMap
import tests.WordVectors

/-!
# Memory map vectors

Prints inputs of three of the core's functions and the specification's answers,
for `rust/odo-core-image`.  This file does not import the core.  Function 0 is
`append`, 1 is `access` and 2 is `buffer`, each with its words in the core's
order.  `access` and `buffer` are asked only about regions `append` accepts,
which are the ones the core is ever given; what a search answers is in
`tests/WholeMemoryMapVectors.lean`.
-/

open Odo Odo.Spec.Decode Odo.Spec.GuestMem Odo.Spec.MemoryMap WordVectors

/-- The word the core answers a refusal with. -/
def refusalWord : Refusal → Nat
  | .unmapped => 2 ^ 64 - 1
  | .straddles => 2 ^ 64 - 2
  | .notAllowed => 2 ^ 64 - 3
  | .misaligned => 2 ^ 64 - 4

/-- The word the core answers with. -/
def answerWord : Except Refusal Place → Nat
  | .ok p => p.offset
  | .error e => refusalWord e

/-- The use a word stands for. -/
def useOfWord (w : UInt64) : Use :=
  if w = 0 then .ram else if w = 1 then .rom else .device (w.toNat - 2)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for base in [[0x3000, 0x4000, 0x2000], [0, 0, 0xfffffffffffff000]] do
    for w in around base do
      if let [low, address, size] := w then
        let answer := match append [⟨⟨⟨0⟩, low⟩, .ram⟩] .ram ⟨address⟩ size with
          | .ok m => limit m
          | .error e => e.code.toNat
        line 0 w (some answer)
  for base in [[0x4ff8, 0x4000, 0x2000, 0, 3], [0x5ffc, 0x4000, 0x2000, 1, 2],
      [0x4104, 0x4000, 0x1000, 2, 6], [0xffffffffffffeffe, 0xffffffffffffe000, 0x1000, 0, 1]] do
    for w in around base do
      if let [address, at_, size, use, last] := w then
        if let .ok m := append [] (useOfWord use) ⟨at_⟩ size then
          if last < 8 then
            let width := Width.ofSas (last.toNat % 4)
            line 1 w (some (answerWord (resolve m ⟨address⟩ width (last ≥ 4))))
          line 2 w (some (answerWord (resolveRam m ⟨address⟩ last.toNat)))
