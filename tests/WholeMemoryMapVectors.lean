-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.MemoryMap

/-!
# Whole memory map vectors

Prints address maps being built and searched, and the specification's answers,
for `rust/odo-core-image`.  This file does not import the core.  A line is a
word and decimal numbers:

* `error CODE NAME`: a reason an Odo operation is refused, and its code;
* `map`: a new, empty map;
* `add USE BASE SIZE CODE`: a region added, and the refusal's code or 0;
* `access ADDRESS WIDTH WRITE OK X Y`: an access of 2^WIDTH bytes, with its
  region's position and the offset in it, or the refusal's position in
  `Refusal` and 0;
* `buffer ADDRESS LENGTH OK X Y`: likewise, for a buffer.
-/

open Odo Odo.Spec.Decode Odo.Spec.GuestMem Odo.Spec.MemoryMap

/-- A use as the word the core takes. -/
def useWord : Use → Nat
  | .ram => 0
  | .rom => 1
  | .device i => 2 + i

/-- The columns of an answer. -/
def answer : Except Refusal Place → List Nat
  | .ok p => [1, p.index, p.offset]
  | .error e => [0, e.ctorIdx, 0]

/-- Prints a line. -/
def say (name : String) (columns : List Nat) : IO Unit :=
  IO.println (" ".intercalate (name :: columns.map toString))

/-- Every reason, and its name. -/
def errors : List (OdoError × String) :=
  [(.misaligned, "misaligned"), (.invalidRange, "invalidRange"), (.overlap, "overlap"),
    (.capacityExhausted, "capacityExhausted"), (.notFound, "notFound")]

/-- A board like the first target's, with refused regions among the others. -/
def board : List (Use × UInt64 × UInt64) :=
  [(.rom, 0, 0x4000), (.device 0, 0x4000, 0x1000), (.ram, 0x4000, 0x1000), (.ram, 0x5000, 0),
    (.ram, 0x5800, 0x1000), (.device 1, 0x8000000, 0x10000), (.ram, 0, 0x1000),
    (.device 2, 0x9000000, 0x1000), (.ram, 0x40000000, 0x10000000),
    (.ram, 0xfffffffffffff000, 0x1000), (.ram, 0x80000000, 0x1000),
    (.ram, 0xffffffffffffe000, 0x1000)]

/-- `n` regions of one page, each with a gap of a page after it. -/
def pages (n : Nat) : List (Use × UInt64 × UInt64) :=
  (List.range n).map fun i =>
    (if i % 3 = 0 then .ram else if i % 3 = 1 then .rom else .device i,
      UInt64.ofNat (0x10000 + 0x2000 * i), 0x1000)

/-- Builds a map a region at a time, prints it, and asks about addresses around
the edges of every region. -/
def ask (regions : List (Use × UInt64 × UInt64)) : IO Unit := do
  say "map" []
  let mut m : Map := []
  for (use, base, size) in regions do
    let next := append m use ⟨base⟩ size
    let code := match next with
      | .ok _ => 0
      | .error e => e.code.toNat
    say "add" [useWord use, base.toNat, size.toNat, code]
    if let .ok m' := next then m := m'
  let edges := regions.flatMap fun (_, base, size) =>
    [base - 1, base, base + 1, base + 4, base + size - 8, base + size - 2, base + size - 1,
      base + size]
  for a in 0x2000 :: 0xffffffffffffffff :: edges do
    for write in [false, true] do
      for width in List.range 4 do
        say "access" ([a.toNat, width, write.toNat] ++
          answer (resolve m ⟨a⟩ (Width.ofSas width) write))
    for length in [0, 1, 0x1000, 0x1001, 0xffffffffffffffff] do
      say "buffer" ([a.toNat, length] ++ answer (resolveRam m ⟨a⟩ length))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for (e, name) in errors do
    IO.println s!"error {e.code} {name}"
  ask []
  ask board
  for n in [1, 2, 3, 4, 7, 8, 16] do
    ask (pages n)
