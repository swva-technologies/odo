-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Virtqueue

/-!
# Whole virtqueue vectors

Prints chains that a device takes and gives back, for `rust/odo-core-image`.  This file
does not import the core.  The guest's memory is hostile: what a line says a read
returned has nothing to do with what an earlier one of the same word did, and a replay
fails if it reads a word that is not the next one here.  A line is decimal numbers, the
first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new queue: its size and features, then the use (0 RAM, 1 ROM),
  base and size of three regions |
| 1 | a take into one of two chains, as below |
| 2 | that chain given back: which, the bytes written, and 0, or 1 with the place,
  element and index |
| 3 | an ask whether to interrupt: whether the driver names an index, its flags, the index,
  and 0 or 1 |
| 4 | a device about to sleep: the index published, 0, or 1 and the index it names, and as below |

A take is the chain, the index published, the place read of the available ring (2^16 if
none) and what it held, the number of descriptors read and for each its entry, address
and detail, and then 0 (no chain waits), 1 with the number of buffers and for each its
region, offset, length and whether it is written, or 2 and the refusal's number.  A
device that would sleep is told 0 if no chain waits, 1 if one does, or 2 for too many.
-/

open Odo.Spec.MemoryMap Odo.Spec.Virtqueue

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- The guest's memory: RAM, ROM right after it, and more RAM. -/
def regions : List (Use × Nat × Nat) :=
  [(.ram, 0x40000000, 0x10000), (.rom, 0x40010000, 0x1000), (.ram, 0x100000000, 0x200000000)]

/-- The map of it. -/
def map : Map := regions.map fun (use, base, size) => ⟨⟨⟨.ofNat base⟩, .ofNat size⟩, use⟩

/-- A refusal's number. -/
def Odo.Spec.Virtqueue.Refusal.number : Refusal → Nat
  | .entryOutOfRange => 0
  | .cycle => 1
  | .indirect => 2
  | .order => 3
  | .outOfBounds => 4
  | .tooLong => 5
  | .overrun => 6

/-- The descriptors of `script` that a walk reads, and the entry it asks for each. -/
def asked (size : Nat) : List Descriptor → List Buffer → Nat → List (Nat × Descriptor)
  | [], _, _ => []
  | d :: rest, sofar, entry => match accept map size sofar entry d with
    | .error .entryOutOfRange | .error .cycle => []
    | .error _ => [(entry, d)]
    | .ok b => (entry, d) :: if d.goesOn then asked size rest (b :: sofar) d.next.toNat else []

/-- A chain from `head`, as a driver might write it.  `draw` gives random numbers.  At
the place `fault` it gets something wrong, and after it goes on as if it had not. -/
def script (size length head fault : Nat) (draw : Nat → Nat) : List Descriptor :=
  let step := 2 * (draw 0 % size) + 1
  let readable := draw 1 % (length + 1)
  (List.range (size + 1)).map fun k =>
    let r := draw (k + 2)
    let bytes := if r % 8 = 0 then 0 else r / 8 % 0x1000
    let address := match r / 0x8000 % 4 with
      | 0 => 0x40010000 - max bytes 1
      | 1 => 0x100000000 + r / 0x20000
      | _ => 0x40000000 + r / 0x20000 % 0xf000
    let flags := (if k + 1 < length then 1 else 0) + if readable ≤ k then 2 else 0
    let next := (head + (k + 1) * step) % size
    let (address, bytes, flags, next) := if k ≠ fault then (address, bytes, flags, next) else
      match r / 0x80000 % 9 with
      | 0 => (address, bytes, flags ||| 1, size + r % 3)
      | 1 => (address, bytes, flags ||| 1, (head + r % (k + 1) * step) % size)
      | 2 => (address, bytes, flags ||| 4, next)
      | 3 => (address, bytes, flags ^^^ 2, next)
      | 4 => (0x40010000 - bytes + 1, bytes, flags, next)
      | 5 => (0x40010000, bytes, flags, next)
      | 6 => (r * 0x100000001, bytes, flags, next)
      | 7 => (0x100000000, 0xffffffff - r % 0x3000, flags, next)
      | _ => (address, bytes, flags ||| 1, next)
    ⟨.ofNat address, .ofNat bytes, .ofNat flags, .ofNat next⟩

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for (size, rounds, named) in ([(1, 200, true), (2, 300, false), (8, 1200, true), (8, 300, false),
      (64, 500, true), (128, 200, true)] : List (Nat × Nat × Bool)) do
    -- The other features are none of the queue's concern.
    say ([0, size, 2 ^ 32 + 2 ^ 28 + if named then 2 ^ 29 else 0] ++
      regions.flatMap fun (use, base, length) =>
        [if use = .rom then 1 else 0, base, length])
    let mut p : Position := ⟨size, 0, 0, 0⟩
    let mut held : List (Option Nat) := [none, none]
    let mut published : UInt16 := 0
    for i in List.range rounds do
      seed := seed * 6364136223846793005 + 1442695040888963407
      let start := seed
      let draw : Nat → Nat := fun k =>
        let x := (start + UInt64.ofNat k) * 0xff51afd7ed558ccd
        let x := (x ^^^ x >>> 33) * 0xc4ceb9fe1a85ec53
        (x >>> 24).toNat
      let which := draw 1000 % 2
      -- The driver publishes more, but seldom more than it may.
      if published = p.taken then published := published + UInt16.ofNat (draw 1001 % (size + 1))
      let index := if draw 1002 % 32 = 0 then UInt16.ofNat (draw 1003) else published
      let head := if draw 1004 % 32 = 0 then draw 1005 % 65536 else draw 1005 % size
      -- Now and then a chain of the whole table that ends, or that goes on.
      let length : Nat := match draw 1006 % 16 with
        | 0 => size
        | 1 => size + 1
        | _ => draw 1007 % (min size 12) + 1
      let fault := if draw 1008 % 2 = 0 then draw 1009 % length else size + 1
      let last := length == size + 1 && draw 1010 % 2 == 0
      let descriptors := script size length head (if last then size - 1 else fault) draw
      let reads : Reads := fun k _ => descriptors.getD k ⟨0, 0, 0, 0⟩
      let answer := take map p index (fun _ => .ofNat head) reads
      let looked := match waiting size index p.taken with
        | none | some 0 => none
        | some _ => some (slot size p.taken)
      let read := if looked.isSome then asked size descriptors [] head else []
      say ([1, which, index.toNat, looked.getD (2 ^ 16), head, read.length] ++
        (read.flatMap fun (entry, d) => [entry, d.address.toNat,
          d.length.toNat + 2 ^ 32 * d.flags.toNat + 2 ^ 48 * d.next.toNat]) ++
        match answer with
        | .ok (none, _) => [0]
        | .ok (some c, _) => [1, c.buffers.length] ++ c.buffers.flatMap fun b =>
          [b.place.index, b.place.offset, b.length, b.writable.toNat]
        | .error e => [2, e.number])
      held := held.set which none
      if let .ok (some c, after) := answer then
        p := after
        held := held.set which (some c.head)
      -- Chains go back in any order, and some never do.
      if i % 3 ≠ 0 then
        let which := draw 1011 % 2
        let written := draw 1012 % 2 ^ 32
        match held.getD which none with
        | none => say [2, which, written, 0]
        | some head =>
          let (r, after) := give p head (.ofNat written)
          p := after
          held := held.set which none
          say [2, which, written, 1, r.place, r.element, r.index.toNat]
      -- The driver names an index near the last one given back, and sets its flags as it likes.
      if draw 1013 % 3 = 0 then
        let flags := UInt16.ofNat (draw 1014)
        let event := p.returned + 1 - UInt16.ofNat (draw 1015 % 6)
        let (told, after) := signal p (if named then .index event else .flags flags)
        p := after
        say [3, named.toNat, flags.toNat, event.toNat, told.toNat]
      if draw 1016 % 4 = 0 then
        let index := match draw 1017 % 8 with
          | 0 => UInt16.ofNat (draw 1018)
          | 1 | 2 => p.taken
          | _ => published
        let named := if named then [1, (listen p).toNat] else [0]
        say ([4, index.toNat] ++ named ++ [match waiting size index p.taken with
          | none => 2
          | some 0 => 0
          | some _ => 1])
