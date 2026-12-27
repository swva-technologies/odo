-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Focus.Spec
import tests.WordVectors

/-!
# Vectors for who hears the keyboard

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  The core's words are read as the
keys that they stand for, and `Seat.take` and `Held.with` say what comes of them.
-/

open Odo.Spec.Focus WordVectors

/-- What `Seat.take` does when a key goes down or up: 0 if nothing is said, 1 if the listener
hears it, and 2 if the focus goes back to Odo. -/
def asked (code down held told first second : UInt64) : Nat :=
  let code := code.toNat
  let others : Held := fun c =>
    if c < 64 then first.toNat.testBit c else second.toNat.testBit (c - 64)
  let own := fun (word : UInt64) => word.toNat.testBit (code % 64)
  let seat : Seat := ⟨some 0, others.with code (own held), nothing.with code (own told)⟩
  let after := seat.take (.key code (down != 0))
  if after.1.focus = none then 2 else after.2.length

/-- A key's word after it goes down or up. -/
def marked (code down word : UInt64) : Nat :=
  let before : Held := fun c => word.toNat.testBit c
  let after := before.with (code.toNat % 64) (down != 0)
  (List.range 64).foldl (fun sum c => sum + if after c then 2 ^ c else 0) 0

/-- The first key that is believed other than it is. -/
def differs (before now : UInt64) : Nat :=
  match (List.range 64).find? fun c => before.toNat.testBit c != now.toNat.testBit c with
  | none => 128
  | some c => if now.toNat.testBit c then c + 64 else c

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let every : UInt64 := 0xffffffffffffffff
  for code in (List.range 322).map UInt64.ofNat do
    let bit : UInt64 := 1 <<< (code % 64)
    for (held, told) in [(0, 0), (bit, bit), (bit, 0), (every ^^^ bit, every ^^^ bit)] do
      for down in [0, 1] do
        line 1 [code, down, held, told, 0, 0] (some (asked code down held told 0 0))
    line 1 [code, 1, 0, 0, every, every] (some (asked code 1 0 0 every every))
  -- The chord with every way to hold its other keys, and with a key beside each of them.
  for i in ([28, 29, 30, 33, 55, 56, 57] : List UInt64) do
    for j in ([29, 32, 33, 34, 35, 36, 37, 56] : List UInt64) do
      let (a, b) := ((1 : UInt64) <<< i, (1 : UInt64) <<< j)
      for (first, second) in [(a ||| b, 0), (a, b), (0, a ||| b)] do
        line 1 [1, 1, 0, 0, first, second] (some (asked 1 1 0 0 first second))
  for code in [0, 1, 63, 64, 100, 0x112] do
    for down in [0, 1] do
      for word in edges do line 0 [code, down, word] (some (marked code down word))
  for w in around [0x100, 0x1000] do
    if let [before, now] := w then line 2 w (some (differs before now))
  for i in List.range 64 do
    for rest in ([0, every, 0x123456789abcdef0] : List UInt64) do
      let now := rest ^^^ (every <<< .ofNat i)
      line 2 [rest, now] (some (differs rest now))
