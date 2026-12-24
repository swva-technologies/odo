-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Vectors for functions on words

What the vector generators of the cores that take and return words have in
common.  A line is a function's number, seven words and the answer, in decimal;
a function that takes fewer words ignores the rest, which are 0.
-/

namespace WordVectors

/-- Words at which a comparison, a sum or a mask is likely to go wrong. -/
def edges : List UInt64 :=
  [0, 1, 2, 3, 0x38, 0x40, 0xfff, 0x1000, 0x1001, 0x2000, 0x3000, 0x7ffffffff000, 0x800000000000,
    0x800000000001, 0x8000000000000000, 0xfffffffffffff000, 0xffffffffffffffff]

/-- `base` with one word replaced by each edge or with one of its bits
flipped, and with each pair of words replaced by each pair of edges. -/
def around (base : List UInt64) : List (List UInt64) :=
  let places := List.range base.length
  let near := fun w => [w - 1, w, w + 1]
  let ones := places.flatMap fun i =>
    (edges ++ near (base.getD i 0) ++ base ++
      (List.range 64).map fun b => base.getD i 0 ^^^ ((1 : UInt64) <<< UInt64.ofNat b)).map
      (base.set i ·)
  let twos := places.flatMap fun i => (places.filter (i < ·)).flatMap fun j =>
    edges.flatMap fun x => edges.map fun y => (base.set i x).set j y
  base :: ones ++ twos

/-- Prints a line. -/
def line (function : Nat) (inputs : List UInt64) (answer : Option Nat) : IO Unit :=
  let words := inputs.map UInt64.toNat ++ List.replicate (7 - inputs.length) 0
  IO.println (" ".intercalate ((function :: words ++ [answer.getD 0]).map toString))

end WordVectors
