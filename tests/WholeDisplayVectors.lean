-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Display.Spec

/-!
# Whole display vectors

Prints what guests ask of their screen devices and what the devices then do, for
`rust/odo-core-image`.  This file does not import the core.

The guest's memory has 64 KiB from address 0 on, and the byte at `a` is
`(7 * a + a / 256 + turn) % 256`, where `turn` counts a device's lines.  The device's slots are
all zeros at the start.  A line is decimal numbers:

| First | Rest |
|---|---|
| 0 | the bytes in each of a new device's 3 slots, then its screen's width and height; a picture may be in 4 pieces |
| 1 | a request: its queue, its length, its 7 words, the number of pieces listed after it, and for each its address and length; then what came of it, as below |

What came of a request is the sum of the answer's bytes, what is shown (its slot and 1, or 0, then its
part), the pointer (its place, its slot and 1, or 0, and the pixel that points), and the sum of
each slot's bytes.  A sum is of a list `b`: from 0 on, `s` becomes `(31 * s + b) % 2 ^ 32`.
-/

open Odo.Spec.Display Odo.Spec.VirtioGpu

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- The sum of some bytes. -/
def sum (bytes : List Nat) : Nat := bytes.foldl (fun s b => (31 * s + b) % 2 ^ 32) 0

/-- The bytes of the guest's memory. -/
def memory : Nat := 0x10000

/-- Random numbers. -/
abbrev Draw := StateT UInt64 IO

/-- A number below `n`. -/
def below (n : Nat) : Draw Nat := do
  let seed := (← get) * 6364136223846793005 + 1442695040888963407
  set seed
  return (seed >>> 33).toNat % n

/-- One of a list. -/
def oneOf (l : List Nat) : Draw Nat := do return l.getD (← below l.length) 0

/-- A part of a picture of this size, now and then not in it. -/
def anyPart (width height : Nat) : Draw Rectangle := do
  if (← below 3) = 0 then return ⟨0, 0, width, height⟩
  let x ← below width
  let y ← below height
  let whole ← below 4
  let more := if (← below 12) = 0 then 1 else 0
  if whole = 0 then return ⟨0, y, width, height - y + more⟩
  return ⟨x, y, 1 + (← below (width - x)) + more, 1 + (← below (height - y))⟩

/-- A command, most often one that makes sense to the device. -/
def anyCommand (d : Device) : Draw Command := do
  let there := d.slots.filterMap (·.map (·.number))
  let picture ← if (← below 4) = 0 then below 5 else oneOf there
  let (width, height, bytes) := match d.picture? picture with
    | some (_, p) => (p.width, p.height, p.pieces.sum)
    | none => (4, 4, 64)
  match ← below 16 with
  | 0 => return .screenSize
  | 1 | 2 | 3 =>
    let format := if (← below 2) = 0 then Format.transparent else .opaque
    return .create (← below 5) format (1 + (← below 12)) (1 + (← below 12))
  | 4 => return .forget picture
  | 5 => return .show (← anyPart width height) picture
  | 6 => return .blank
  | 7 => return .refresh (← anyPart width height) picture
  | 8 | 9 | 10 =>
    let part ← anyPart width height
    let offset := match ← below 4 with
      | 0 => 0
      | 1 => bytes - min bytes (((part.height - 1) * width + part.width) * 4)
      | _ => (part.y * width + part.x) * 4
    return .copy part (offset + (← oneOf [0, 0, 0, 0, 1, 2 ^ 40, 2 ^ 64 - 64])) picture
  | 11 | 12 | 13 => return .attach picture (← oneOf [1, 2, 3, 4, 4, 5])
  | 14 => if (← below 3) = 0 then return .detach picture else return .movePointer 7 (← below 99)
  | _ => return .pointer (← below 99) (← below 99) picture (← below 9) (← below 9)

/-- The pieces that a guest lists for a picture of so many bytes: `count` of them, or now and
then one less. -/
def anyPieces (count bytes : Nat) : Draw (List (Nat × Nat)) := do
  let count := if (← below 9) = 0 then count - 1 else count
  let mut pieces := []
  let mut left := bytes
  for i in List.range count do
    let length ← if i + 1 = count then pure (left + (← oneOf [0, 0, 0, 5])) else below (left + 1)
    left := left - min left length
    let length ← if (← below 25) = 0 then oneOf [0, memory, 2 ^ 32 - 1] else pure length
    pieces := pieces ++ [(← below (memory - bytes - 5), length)]
  return pieces

/-- Prints one request and what comes of it. -/
def request (d : Device) (turn : Nat) (slots : List (List Nat)) (where' : List (List Nat)) :
    Draw (Device × List (List Nat) × List (List Nat)) := do
  let c ← anyCommand d
  let fence ← below 3
  let fence := if fence = 0 then none else some (fence * 2 ^ 40 + turn)
  let whole := c.bytes fence
  -- Now and then a request that is cut short, longer than it need be, or on the wrong queue.
  let length ← match ← below 20 with
    | 0 => below 57
    | 1 => pure 56
    | _ => pure whole.length
  let bytes := (whole ++ List.replicate 32 0).take length
  let queue := if (← below 40) = 0 then Queue.cursor else c.queue
  let (listed, taken) ← match c with
    | .attach number count =>
      let size := ((d.picture? number).map (·.2.size)).getD 100
      let listed ← anyPieces count size
      let fits := listed.all fun p => p.1 + p.2 ≤ memory
      pure (listed, if fits && listed.length = count then some (listed.map (·.2)) else none)
    | _ => pure ([], none)
  let o := d.take queue bytes taken
  -- Where the pieces in each slot begin.
  let where' := match c with
    | .attach number _ =>
      match d.picture? number with
      | some (slot, _) => if o.answer = .done then where'.set slot (listed.map (·.1)) else where'
      | none => where'
    | _ => where'
  let slots := match o.copied with
    | none => slots
    | some (slot, moves) =>
      let new := moves.foldl (fun (a : Array Nat) m =>
        let address := ((where'.getD slot []).getD m.piece 0) + m.from
        a.set! m.to ((7 * address + address / 256 + turn) % 256)) (slots.getD slot []).toArray
      slots.set slot new.toList
  let padded := bytes ++ List.replicate (56 - bytes.length) 0
  let words := (List.range 7).map fun i => Odo.Spec.VirtioDevice.number padded (8 * i) 8
  let shown := match o.device.shown with
    | none => [0, 0, 0, 0, 0]
    | some s => (s.slot + 1) :: s.part.words
  let pointer := o.device.pointer
  let image := match pointer.image with
    | none => [0, 0, 0]
    | some (slot, x, y) => [slot + 1, x, y]
  say ([1, if queue = .cursor then 1 else 0, length] ++ words ++
    [listed.length] ++ listed.flatMap (fun p => [p.1, p.2]) ++
    [sum ((o.answer.bytes (fence? bytes)).map (·.toNat))] ++ shown ++ [pointer.x, pointer.y] ++
    image ++ slots.map sum)
  return (o.device, slots, where')

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for room in [64, 256, 400, 576] do
    for screen in [(1280, 720), (1, 4096)] do
      say [0, room, screen.1, screen.2]
      let mut d := Device.new ⟨3, room, 4, screen.1, screen.2⟩
      let mut slots := List.replicate 3 (List.replicate room 0)
      let mut where' : List (List Nat) := List.replicate 3 []
      for turn in List.range 400 do
        let ((d', slots', where''), seed') ← (request d turn slots where').run seed
        d := d'; slots := slots'; where' := where''; seed := seed'
