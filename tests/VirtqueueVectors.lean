-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Virtqueue
import tests.WordVectors

/-!
# Split virtqueue vectors

Prints inputs of the core's ten functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  The functions are `waiting`
(0), `check`, `admit`, `mark`, `next`, `slot`, `advance`, `element`, `owe`
and `signal` (9), each with its words in the core's order.
-/

open Odo.Spec.MemoryMap Odo.Spec.Virtqueue WordVectors

/-- RAM at every address a page can end at. -/
def everywhere : Map := [⟨⟨⟨0⟩, 0xfffffffffffff000⟩, .ram⟩]

/-- A buffer that was accepted before. -/
def before (entry length : Nat) (writable : Bool) : Buffer := ⟨entry, ⟨0, 0⟩, length, writable⟩

/-- The core's word for all of a descriptor but its address. -/
def detail (d : Descriptor) : Nat :=
  d.length.toNat + 2 ^ 32 * d.flags.toNat + 2 ^ 48 * d.next.toNat

/-- The core's word for the entries met, of the 64 that `entry` is among. -/
def seenWord (met : List Nat) (entry : Nat) : Nat :=
  ((List.range 64).map fun bit =>
    if met.contains (entry / 64 * 64 + bit) then 2 ^ bit else 0).sum

/-- The core's word for a walk. -/
def walkWord (sofar : List Buffer) : Nat :=
  total sofar + if sofar.any (·.writable) then 2 ^ 33 else 0

/-- Prints a line of numbers. -/
def say (function : Nat) (inputs : List Nat) (answer : Nat) : IO Unit :=
  line function (inputs.map UInt64.ofNat) (some answer)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let sizes : List Nat := (List.range 16).map (2 ^ ·)
  let indices : List UInt16 := [0, 1, 2, 7, 8, 0xff, 0x100, 0x7fff, 0x8000, 0x8001, 0xfffe, 0xffff]
  for size in sizes do
    for own in indices do
      say 5 [size, own.toNat] (slot size own)
      for ahead in indices ++ [size - 1, size, size + 1].map UInt16.ofNat do
        let published : UInt16 := own + ahead
        say 0 [size, published.toNat, own.toNat] ((waiting size published own).getD (2 ^ 16))
  for index in List.range 65536 do
    if index % 97 = 0 || 65500 < index then
      let p : Position := ⟨256, 0, UInt16.ofNat index, 0⟩
      say 6 [index] (give p 0 0).2.returned.toNat
  for head in indices do
    for written in ([0, 1, 0x1000, 0x7fffffff, 0x80000000, 0xffffffff] : List UInt32) do
      say 7 [head.toNat, written.toNat] (give ⟨8, 0, 0, 0⟩ head.toNat written).1.element
  -- Who is told.  The core's count of chains stops at 2^16.
  let counts : List Nat := [0, 1, 2, 3, 7, 8, 0xff, 0x7fff, 0x8000, 0xfffe, 0xffff, 0x10000,
    0x10001,
    0x18000, 0x20000]
  for owed in counts do
    say 8 [min owed (2 ^ 16)] (min (give ⟨8, 0, 0, owed⟩ 0 0).2.owed (2 ^ 16))
    for returned in indices do
      let p : Position := ⟨8, 0, returned, owed⟩
      let near := counts.flatMap fun k => [returned - UInt16.ofNat k,
        returned - UInt16.ofNat (k + 1)]
      for asked in indices ++ near do
        let words := [asked.toNat, returned.toNat, min owed (2 ^ 16)]
        say 9 (0 :: words) (signal p (.flags asked)).1.toNat
        say 9 (1 :: words) (signal p (.index asked)).1.toNat
  -- Descriptors, after every kind of buffer.
  let lengths : List UInt32 := [0, 1, 0x1000, 0x7fffffff, 0x80000000, 0xffffffff]
  let bytes : List Nat :=
    [0, 1, 2, 0xfffff000, 0xfffff001, 0x7fffffff, 0x80000000, 0x80000001, 0xffffffff, 2 ^ 32]
  for flags in (List.range 16 ++ [0x7ff8, 0x8000, 0xfff8, 0xfffb, 0xffff] : List Nat) do
    for next in ([0, 1, 0x8000, 0xffff] : List UInt16) do
      for length in lengths do
        let d : Descriptor := ⟨0, length, .ofNat flags, next⟩
        say 4 [detail d] (if d.goesOn then d.next.toNat else 2 ^ 16)
        for already in bytes do
          for writable in [false, true] do
            let sofar := [before 0 already writable]
            let answer := match accept everywhere 2 sofar 1 d with
              | .ok b => walkWord (b :: sofar)
              | .error .indirect => 2 ^ 63
              | .error .order => 2 ^ 63 + 1
              | .error _ => 2 ^ 63 + 2
            say 1 [detail d, walkWord sofar] answer
  -- Entries.
  let good : Descriptor := ⟨0, 0, 0, 0⟩
  for size in sizes do
    for entry in [0, 1, 62, 63, 64, 65, 127, 128, size - 1, size, size + 1, 0x7fff, 0xffff] do
      for met in [[], [entry], [entry + 1, entry - 1], [entry + 64], [entry % 64],
          (List.range 64).map (entry / 64 * 64 + ·),
          ((List.range 64).map (entry / 64 * 64 + ·)).filter (· != entry)] do
        let word := seenWord met entry
        let answer := match accept everywhere size (met.map (before · 0 false)) entry good with
          | .error .entryOutOfRange => 1
          | .error _ => 2
          | .ok _ => 0
        say 2 [entry, size, word] answer
        say 3 [entry, word] (seenWord (entry :: met) entry)
