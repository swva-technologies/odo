-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Elf

/-!
# Whole program file vectors

Prints program files and the segments the specification takes from each, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal
numbers: the file's length in bytes; how many words are given, and those words,
which are the file's first; then 0 if the file is refused, or 1, the entry point
and the number of segments, and for each its permission's position in
`Permission`, its address, where its bytes are in the file, how many the file
holds and how many bytes of memory it fills.
-/

open Odo.Spec.Elf

/-- The specification's answer about a file of `length` bytes with these words. -/
def load (length : Nat) (words : List UInt64) : Option (List Segment) := do
  let w := fun i => words.getD i 0
  let count ← segments? ⟨w 0, w 1, w 2, w 4, w 6, w 7⟩ (.ofNat length)
  scan length firstAddress ((List.range count).map fun i =>
    let p := fun j => w (8 + 7 * i + j)
    ⟨p 0, p 1, p 2, p 4, p 5⟩)

/-- Prints a file and its answer. -/
def say (length : Nat) (words : List UInt64) : IO Unit :=
  let answer := match load length words with
    | none => [0]
    | some segments => 1 :: (words.getD 3 0).toNat :: segments.length ::
        segments.flatMap fun s => [s.permission.ctorIdx, s.address, s.offset, s.fileBytes, s.bytes]
  IO.println (" ".intercalate
    ((length :: words.length :: words.map UInt64.toNat ++ answer).map toString))

/-- A file header that announces `count` segments. -/
def header (count : Nat) : List UInt64 :=
  [0x00010102464c457f, 0, 0x0000000100b70002, 0x201000, 64, 0, 0x0038004000000000, .ofNat count]

/-- Segment `i` of a good file: two pages apart, and each of another size.  The
words that are not read hold what must not matter. -/
def segment (i : Nat) : List UInt64 :=
  [([0x400000001, 0x500000001, 0x600000001] : List UInt64).getD (i % 3) 0, .ofNat (960 + 8 * i),
    .ofNat (0x200000 + 0x2000 * i), 0x99, .ofNat (5 * i), .ofNat (0x1000 + 5 * i), 0x99]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for count in List.range 18 do
    let segments := (List.range count).map segment
    let whole := header count ++ segments.flatten
    -- The last length ends the file inside the last segment.
    for length in [2048, 64 + 56 * count, 63 + 56 * count, 960 + 13 * (count - 1),
        959 + 13 * (count - 1)] do
      say length whole
    -- One segment too low, too long, in the wrong place, or of no kind.
    for i in List.range count do
      let s := segment i
      for bad in [s.set 2 (s.getD 2 0 - 0x2000), s.set 2 (s.getD 2 0 - 0x1000),
          s.set 2 (s.getD 2 0 + 8), s.set 5 0x2001, s.set 5 0x2000, s.set 5 0, s.set 1 2048,
          s.set 4 0x1000, s.set 4 0xffffffffffffffff, s.set 0 0x700000001, s.set 0 0x400000002,
          s.set 3 0, s.set 6 0] do
        say 2048 (header count ++ (segments.set i bad).flatten)
  for i in List.range 8 do
    for bit in List.range 64 do
      let h := (header 2).set i ((header 2).getD i 0 ^^^ ((1 : UInt64) <<< .ofNat bit))
      say 2048 (h ++ segment 0 ++ segment 1)
