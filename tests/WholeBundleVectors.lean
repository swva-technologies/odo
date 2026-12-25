-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Bundle

/-!
# Whole bundle vectors

Prints boot bundles and the items the specification finds in each, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal
numbers: how many bytes the reader has; how many words are given, and those
words, which are the first it has; then 0 if the bundle is refused, or 1 and the
number of items, and for each its kind's position in `Kind`, its offset and its
length.
-/

open Odo.Spec.Bundle

/-- The specification's answer about these words, of a reader with `length`
bytes. -/
def read (length : Nat) (words : List UInt64) : Option (List Item) := do
  let w := fun i => words.getD i 0
  let count ← items? ⟨w 0, w 1, w 2, w 3⟩ (.ofNat length)
  scan (w 2).toNat (tableEnd count) ((List.range count).map fun i =>
    let e := fun j => w (4 + 4 * i + j)
    ⟨e 0, e 1, e 2, e 3⟩)

/-- Prints a bundle and its answer. -/
def say (length : Nat) (words : List UInt64) : IO Unit :=
  let answer := match read length words with
    | none => [0]
    | some items => 1 :: items.length ::
        items.flatMap fun i => [i.kind.ctorIdx, i.offset, i.length]
  IO.println (" ".intercalate
    ((length :: words.length :: words.map UInt64.toNat ++ answer).map toString))

/-- Item `i` of a good bundle: a page, less a few bytes. -/
def entry (i : Nat) : List UInt64 :=
  [.ofNat (i % 3 + 1), .ofNat (0x1000 * (i + 1)), .ofNat (0x1000 - 5 * i), 0]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for count in List.range 4 do
    let total := 0x1000 * (count + 1)
    let header : List UInt64 := [0x314c444e424f444f, .ofNat count, .ofNat total, 0]
    let entries := (List.range count).map entry
    let whole := header ++ entries.flatten
    for length in [0, 24, 32, 31 + 32 * count, total - 1, total, 0x4000] do
      say length whole
    for i in List.range 4 do
      for bit in List.range 64 do
        say 0x4000
          (header.set i (header.getD i 0 ^^^ ((1 : UInt64) <<< .ofNat bit)) ++ entries.flatten)
    for i in List.range count do
      let e := entry i
      for bad in [e.set 0 0, e.set 0 4, e.set 1 (e.getD 1 0 - 0x1000),
        e.set 1 (e.getD 1 0 + 0x1000),
          e.set 1 (e.getD 1 0 + 8), e.set 2 0, e.set 2 1, e.set 2 0x1000, e.set 2 0x1001,
          e.set 2 0xffffffffffffffff, e.set 3 1] do
        say 0x4000 (header ++ (entries.set i bad).flatten)
