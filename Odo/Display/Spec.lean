-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioGpu.Spec

/-!
# The display device: specification

What a guest's screen device does with the commands of `Odo.Spec.VirtioGpu`.  Each virtual
machine has a device of its own, with so many slots of one size, and a picture that the guest
makes takes one of them until the guest forgets it.

**A picture is copied, never shared.**  The guest draws in its own memory and asks for a part
of the picture to be copied into the slot.  What the screen shows is the slot, so a guest
that changes its memory afterwards changes nothing that is shown.

**Where the guest's memory is.**  A guest names the pieces of memory that hold a picture.  The
machine's address map says of each whether it lies in the memory that the device may reach
(`Odo.Spec.MemoryMap`), and the device keeps only pieces that do.  So a piece is its length
here, and a byte of the guest's is a piece and a place in it.

A part is refused whole if any of it is missing, on either side.
-/

namespace Odo.Spec.Display

open Odo.Spec.VirtioGpu (Command Answer Refusal Rectangle Format)

/-- The bytes of a pixel. -/
def pixel : Nat := 4

/-- What a device was given. -/
structure Limits where
  /-- How many pictures it can hold. -/
  slots : Nat
  /-- The bytes of each slot. -/
  room : Nat
  /-- The most pieces of memory that one picture's bytes may lie in. -/
  pieces : Nat
  /-- The width of the screen that the guest is told of. -/
  width : Nat
  /-- And its height. -/
  height : Nat
  deriving DecidableEq, Repr

/-- A picture that the guest has made. -/
structure Picture where
  /-- The guest's number for it. -/
  number : Nat
  /-- What its pixels mean. -/
  format : Format
  /-- The pixels of a line. -/
  width : Nat
  /-- The lines. -/
  height : Nat
  /-- The lengths of the pieces of the guest's memory that hold its bytes, in order.  There
  are none until the guest attaches them. -/
  pieces : List Nat
  deriving DecidableEq, Repr

/-- The bytes of a line. -/
def Picture.line (p : Picture) : Nat := p.width * pixel

/-- The bytes of the picture. -/
def Picture.size (p : Picture) : Nat := p.line * p.height

/-- The rectangle is wholly in the picture. -/
def Picture.Has (p : Picture) (r : Rectangle) : Prop :=
  r.x + r.width ≤ p.width ∧ r.y + r.height ≤ p.height

instance (p : Picture) (r : Rectangle) : Decidable (p.Has r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- One byte that is copied. -/
structure Move where
  /-- Which of the picture's pieces it comes from. -/
  piece : Nat
  /-- Its place there. -/
  «from» : Nat
  /-- Its place in the picture's slot. -/
  to : Nat
  deriving DecidableEq, Repr

/-- The piece that byte `i` is in, and its place there. -/
def find : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | length :: rest, i =>
    if i < length then some (0, i) else (find rest (i - length)).map fun f => (f.1 + 1, f.2)

/-- Byte `i` of the guest's memory for a picture, copied to `to`. -/
def Picture.move? (p : Picture) (i to : Nat) : Option Move :=
  (find p.pieces i).map fun f => ⟨f.1, f.2, to⟩

/-- Where a part ends in the guest's memory, if it begins at `offset`.  A line of it is as far
from the next as in the picture. -/
def Picture.sourceEnd (p : Picture) (part : Rectangle) (offset : Nat) : Nat :=
  offset + (part.height - 1) * p.line + part.width * pixel

/-- The bytes of a part, line by line, each with its place in the guest's memory and in the
slot. -/
def Picture.moves (p : Picture) (part : Rectangle) (offset : Nat) : List Move :=
  (List.range part.height).flatMap fun row =>
    (List.range (part.width * pixel)).filterMap fun i =>
      p.move? (offset + row * p.line + i) ((part.y + row) * p.line + part.x * pixel + i)

/-- What is on the guest's screen. -/
structure Shown where
  /-- The slot. -/
  slot : Nat
  /-- The part of the picture there. -/
  part : Rectangle
  deriving DecidableEq, Repr

/-- The pointer. -/
structure Pointer where
  /-- The column that it points at. -/
  x : Nat
  /-- The line. -/
  y : Nat
  /-- Its picture's slot, and the column and the line there of the pixel that points. -/
  image : Option (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- A display device. -/
structure Device where
  /-- What it was given. -/
  limits : Limits
  /-- The picture in each slot. -/
  slots : List (Option Picture)
  /-- What is on the screen, if anything. -/
  shown : Option Shown
  /-- The pointer. -/
  pointer : Pointer
  deriving DecidableEq, Repr

/-- A device as the guest finds it. -/
def Device.new (limits : Limits) : Device :=
  { limits, slots := .replicate limits.slots none, shown := none, pointer := ⟨0, 0, none⟩ }

/-- The slot of the picture with this number. -/
def Device.slot? (d : Device) (number : Nat) : Option Nat :=
  d.slots.findIdx? fun s => s.any (·.number == number)

/-- The picture with this number, and its slot. -/
def Device.picture? (d : Device) (number : Nat) : Option (Nat × Picture) := do
  let slot ← d.slot? number
  let picture ← (← d.slots[slot]?)
  return (slot, picture)

/-- What a command does: the device after it, the answer, and the bytes that are copied, with
the slot they go to. -/
structure Outcome where
  /-- The device after it. -/
  device : Device
  /-- What the guest is answered. -/
  answer : Answer
  /-- The slot and the bytes copied to it, if any are. -/
  copied : Option (Nat × List Move) := none
  deriving Repr

/-- Makes a picture, in the first slot that holds none. -/
def Device.create (d : Device) (number : Nat) (format : Format) (width height : Nat) :
    Outcome :=
  let picture : Picture := ⟨number, format, width, height, []⟩
  if (d.picture? number).isSome then ⟨d, .refused .noSuchPicture, none⟩
  else if d.limits.room < picture.size then ⟨d, .noRoom, none⟩
  else match d.slots.findIdx? (·.isNone) with
    | none => ⟨d, .noRoom, none⟩
    | some slot => ⟨{ d with slots := d.slots.set slot (some picture) }, .done, none⟩

/-- Forgets the picture in a slot.  It is no longer shown, and neither is a pointer with it. -/
def Device.forget (d : Device) (slot : Nat) : Device :=
  { d with
    slots := d.slots.set slot none
    shown := d.shown.filter (·.slot != slot)
    pointer := { d.pointer with image := d.pointer.image.filter (·.1 != slot) } }

/-- Keeps the memory that holds a picture.  `pieces` are the lengths that the guest listed, or
nothing if the list is cut short or one of them is not memory that the device may reach. -/
def Device.attach (d : Device) (slot : Nat) (picture : Picture) (count : Nat)
    (pieces : Option (List Nat)) : Outcome :=
  if picture.pieces ≠ [] then ⟨d, .refused .badParameter, none⟩
  else if d.limits.pieces < count then ⟨d, .noRoom, none⟩
  else match pieces with
    | none => ⟨d, .refused .badParameter, none⟩
    | some pieces =>
      ⟨{ d with slots := d.slots.set slot (some { picture with pieces }) }, .done, none⟩

/-- What the device does with a command that `Odo.Spec.VirtioGpu.parse` gave.  `pieces` is for
`attach` alone. -/
def Device.run (d : Device) (c : Command) (pieces : Option (List Nat)) : Outcome :=
  let withPicture (number : Nat) (f : Nat → Picture → Outcome) : Outcome :=
    match d.picture? number with
    | none => ⟨d, .refused .noSuchPicture, none⟩
    | some (slot, picture) => f slot picture
  match c with
  | .screenSize => ⟨d, .screenSize d.limits.width d.limits.height, none⟩
  | .create number format width height => d.create number format width height
  | .forget number => withPicture number fun slot _ => ⟨d.forget slot, .done, none⟩
  | .show part number => withPicture number fun slot picture =>
    if picture.Has part then ⟨{ d with shown := some ⟨slot, part⟩ }, .done, none⟩
    else ⟨d, .refused .badParameter, none⟩
  | .blank => ⟨{ d with shown := none }, .done, none⟩
  | .refresh part number => withPicture number fun _ picture =>
    if picture.Has part then ⟨d, .done, none⟩ else ⟨d, .refused .badParameter, none⟩
  | .copy part offset number => withPicture number fun slot picture =>
    if picture.Has part ∧ picture.sourceEnd part offset ≤ picture.pieces.sum then
      ⟨d, .done, some (slot, picture.moves part offset)⟩
    else ⟨d, .refused .badParameter, none⟩
  | .attach number count => withPicture number fun slot picture =>
    d.attach slot picture count pieces
  | .detach number => withPicture number fun slot picture =>
    ⟨{ d with slots := d.slots.set slot (some { picture with pieces := [] }) }, .done, none⟩
  | .pointer x y number hotX hotY =>
    if number = 0 then ⟨{ d with pointer := ⟨x, y, none⟩ }, .done, none⟩
    else withPicture number fun slot _ =>
      ⟨{ d with pointer := ⟨x, y, some (slot, hotX, hotY)⟩ }, .done, none⟩
  | .movePointer x y => ⟨{ d with pointer := { d.pointer with x, y } }, .done, none⟩

/-- What the device does with a command as it came: a queue and bytes. -/
def Device.take (d : Device) (queue : VirtioGpu.Queue) (bytes : List UInt8)
    (pieces : Option (List Nat)) : Outcome :=
  match VirtioGpu.parse queue bytes with
  | .error why => ⟨d, .refused why, none⟩
  | .ok c => d.run c pieces

/-- What holds of a device whatever its guest asked for. -/
structure Device.Kept (d : Device) : Prop where
  /-- It has as many slots as it was given. -/
  slots : d.slots.length = d.limits.slots
  /-- Every picture is within its slot. -/
  fits : ∀ p, some p ∈ d.slots → p.size ≤ d.limits.room
  /-- Its bytes lie in no more pieces than may be. -/
  pieces : ∀ p, some p ∈ d.slots → p.pieces.length ≤ d.limits.pieces
  /-- No two pictures have the same number. -/
  once : ∀ (i j : Nat) (p q : Picture), d.slots[i]? = some (some p) → d.slots[j]? = some (some q) →
    p.number = q.number → i = j
  /-- What is shown is a part of a picture that is there. -/
  shown : ∀ s, d.shown = some s → ∃ p, d.slots[s.slot]? = some (some p) ∧ p.Has s.part
  /-- The pointer's picture is there. -/
  image : ∀ i, d.pointer.image = some i → ∃ p, d.slots[i.1]? = some (some p)

end Odo.Spec.Display
