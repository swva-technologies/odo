-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioDevice.Spec

/-!
# The screen device's commands: specification

What a guest's driver asks of `virtio-gpu` without 3D, and what it is answered (Virtual
I/O Device 1.2, section 5.7).  Every field is a little-endian number of 32 bits, or two of
them, so a command is a list of words.

A command is parsed from a list of bytes, which is the copy the device took of the
guest's buffer.  `parse` is total: it gives the one command that the bytes stand for, or
says why it is refused, and each refusal is one of the standard's error answers.

**What is offered.**  One screen, and none of the optional features.  So the commands for
3D, for descriptions of a monitor and for shared pictures do not exist here.  Pictures have
four bytes a pixel, blue first, which is what Linux uses: `opaque` for the screen and
`transparent` for the pointer.

**What is left to the device.**  Whether a picture of that number exists, whether a
rectangle lies in it, and how much memory it may take.
-/

namespace Odo.Spec.VirtioGpu

open Odo.Spec.VirtioDevice (number encode)

/-- The queue a command came by. -/
inductive Queue where
  /-- The one for pictures and the screen. -/
  | control
  /-- The one for the pointer's picture and place. -/
  | cursor
  deriving DecidableEq, Repr

/-- A picture's pixels: four bytes, blue, green, red and one more. -/
inductive Format where
  /-- The fourth byte says how much of the pixel covers what is behind it. -/
  | transparent
  /-- The fourth byte means nothing. -/
  | opaque
  deriving DecidableEq, Repr

/-- A format's number. -/
def Format.code : Format → Nat
  | .transparent => 1
  | .opaque => 2

/-- The format of a number, if it is one that is taken. -/
def Format.ofCode? : Nat → Option Format
  | 1 => some .transparent
  | 2 => some .opaque
  | _ => none

/-- A rectangle of pixels. -/
structure Rectangle where
  /-- Its left edge. -/
  x : Nat
  /-- Its upper edge. -/
  y : Nat
  /-- How wide it is. -/
  width : Nat
  /-- How high it is. -/
  height : Nat
  deriving DecidableEq, Repr

/-- A rectangle as its four words. -/
def Rectangle.words (r : Rectangle) : List Nat := [r.x, r.y, r.width, r.height]

/-- What a driver asks for.  A picture is the standard's resource, and its number is the
driver's choice. -/
inductive Command where
  /-- Say how large the screen is. -/
  | screenSize
  /-- Make a picture. -/
  | create (picture : Nat) (format : Format) (width height : Nat)
  /-- Forget a picture. -/
  | forget (picture : Nat)
  /-- Show a part of a picture on the screen. -/
  | «show» (part : Rectangle) (picture : Nat)
  /-- Show nothing. -/
  | blank
  /-- What is shown of this part of a picture is to be what the picture holds. -/
  | refresh (part : Rectangle) (picture : Nat)
  /-- Copy a part of a picture from the guest's memory for it, from this offset there. -/
  | copy (part : Rectangle) (offset picture : Nat)
  /-- The guest's memory for a picture is in so many pieces, which the rest of the buffer
  lists. -/
  | attach (picture pieces : Nat)
  /-- The guest takes a picture's memory back. -/
  | detach (picture : Nat)
  /-- Put the pointer at a place and give it a picture, whose pixel `(hotX, hotY)` is the
  one that points.  Picture 0 hides it. -/
  | pointer (x y picture hotX hotY : Nat)
  /-- Put the pointer at a place. -/
  | movePointer (x y : Nat)
  deriving DecidableEq, Repr

/-- The queue a command belongs on. -/
def Command.queue : Command → Queue
  | .pointer .. | .movePointer .. => .cursor
  | _ => .control

/-- A command's number. -/
def Command.code : Command → Nat
  | .screenSize => 0x100
  | .create .. => 0x101
  | .forget _ => 0x102
  | .show .. | .blank => 0x103
  | .refresh .. => 0x104
  | .copy .. => 0x105
  | .attach .. => 0x106
  | .detach _ => 0x107
  | .pointer .. => 0x300
  | .movePointer .. => 0x301

/-- The words of a command after its header. -/
def Command.body : Command → List Nat
  | .screenSize => []
  | .create picture format width height => [picture, format.code, width, height]
  | .forget picture | .detach picture => [picture, 0]
  | .show part picture => part.words ++ [0, picture]
  | .blank => [0, 0, 0, 0, 0, 0]
  | .refresh part picture => part.words ++ [picture, 0]
  | .copy part offset picture =>
    part.words ++ [offset % 2 ^ 32, offset / 2 ^ 32, picture, 0]
  | .attach picture pieces => [picture, pieces]
  | .pointer x y picture hotX hotY => [0, x, y, 0, picture, hotX, hotY, 0]
  | .movePointer x y => [0, x, y, 0, 0, 0, 0, 0]

/-- Why a command was refused. -/
inductive Refusal where
  /-- There are fewer bytes than the command has. -/
  | short
  /-- No such command exists on its queue, or it uses a feature that is not offered. -/
  | unknown
  /-- There is one screen, number 0. -/
  | noSuchScreen
  /-- No picture has the number 0. -/
  | noSuchPicture
  /-- A picture or a part of one is empty, or its format is not taken. -/
  | badParameter
  deriving DecidableEq, Repr

/-- The number of the standard's answer for a refusal. -/
def Refusal.code : Refusal → Nat
  | .short | .unknown => 0x1200
  | .noSuchScreen => 0x1202
  | .noSuchPicture => 0x1203
  | .badParameter => 0x1205

/-- The words in a header: number, flags, two of the fence, context, ring. -/
def headerWords : Nat := 6

/-- Word `i` of some bytes. -/
def word (bytes : List UInt8) (i : Nat) : Nat := number bytes (4 * i) 4

/-- The fence of a command: a number that the driver waits to see again.  A command too short
for a header has none. -/
def fence? (bytes : List UInt8) : Option Nat :=
  if 4 * headerWords ≤ bytes.length ∧ (word bytes 1).testBit 0 then
    some (word bytes 2 + 2 ^ 32 * word bytes 3)
  else none

/-- A command, if its numbers make sense by themselves. -/
def Command.check (c : Command) : Except Refusal Command :=
  match c with
  | .screenSize | .blank | .pointer .. | .movePointer .. => .ok c
  | .create picture _ width height =>
    if picture = 0 then .error .noSuchPicture
    else if width = 0 ∨ height = 0 then .error .badParameter else .ok c
  | .show part picture | .refresh part picture | .copy part _ picture =>
    if picture = 0 then .error .noSuchPicture
    else if part.width = 0 ∨ part.height = 0 then .error .badParameter else .ok c
  | .forget picture | .detach picture =>
    if picture = 0 then .error .noSuchPicture else .ok c
  | .attach picture pieces =>
    if picture = 0 then .error .noSuchPicture
    else if pieces = 0 then .error .badParameter else .ok c

/-- The command that some bytes stand for.  Bytes after it are not looked at. -/
def parse (queue : Queue) (bytes : List UInt8) : Except Refusal Command :=
  let field i := word bytes (headerWords + i)
  let part : Rectangle := ⟨field 0, field 1, field 2, field 3⟩
  let withWords (count : Nat) (c : Except Refusal Command) : Except Refusal Command :=
    if bytes.length < 4 * (headerWords + count) then .error .short else c
  withWords 0 <|
    -- Only the fence is offered.
    if 2 ≤ word bytes 1 then .error .unknown
    else match queue, word bytes 0 with
      | .control, 0x100 => .ok .screenSize
      | .control, 0x101 => withWords 4 <|
        match Format.ofCode? (field 1) with
        | none => .error .badParameter
        | some format => (Command.create (field 0) format (field 2) (field 3)).check
      | .control, 0x102 => withWords 2 (Command.forget (field 0)).check
      | .control, 0x103 => withWords 6 <|
        if field 4 ≠ 0 then .error .noSuchScreen
        else if field 5 = 0 then .ok .blank
        else (Command.show part (field 5)).check
      | .control, 0x104 => withWords 6 (Command.refresh part (field 4)).check
      | .control, 0x105 => withWords 8
        (Command.copy part (field 4 + 2 ^ 32 * field 5) (field 6)).check
      | .control, 0x106 => withWords 2 (Command.attach (field 0) (field 1)).check
      | .control, 0x107 => withWords 2 (Command.detach (field 0)).check
      | .cursor, 0x300 => withWords 8 <|
        if field 0 ≠ 0 then .error .noSuchScreen
        else .ok (.pointer (field 1) (field 2) (field 4) (field 5) (field 6))
      | .cursor, 0x301 => withWords 8 <|
        if field 0 ≠ 0 then .error .noSuchScreen
        else .ok (.movePointer (field 1) (field 2))
      | _, _ => .error .unknown

/-- Words as the bytes of a buffer. -/
def bytesOf (words : List Nat) : List UInt8 := words.flatMap (encode 4)

/-- A header's words. -/
def header (code : Nat) (fence : Option Nat) : List Nat :=
  match fence with
  | none => [code, 0, 0, 0, 0, 0]
  | some n => [code, 1, n % 2 ^ 32, n / 2 ^ 32, 0, 0]

/-- A command as a driver writes it. -/
def Command.bytes (c : Command) (fence : Option Nat) : List UInt8 :=
  bytesOf (header c.code fence ++ c.body)

/-- A command that a driver can write and that makes sense by itself. -/
def Command.Valid (c : Command) : Prop := (∀ w ∈ c.body, w < 2 ^ 32) ∧ c.check = .ok c

/-- What the driver is answered. -/
inductive Answer where
  /-- It was done. -/
  | done
  /-- The screen has so many pixels in a row and in a column. -/
  | screenSize (width height : Nat)
  /-- It was refused. -/
  | refused (why : Refusal)
  /-- The device has no room for such a picture. -/
  | noRoom
  deriving DecidableEq, Repr

/-- An answer's number. -/
def Answer.code : Answer → Nat
  | .done => 0x1100
  | .screenSize .. => 0x1101
  | .refused why => why.code
  | .noRoom => 0x1201

/-- The most screens the standard has room for. -/
def screens : Nat := 16

/-- The words of an answer after its header.  The answer about the screen's size has six for
each of 16 screens, of which one is there. -/
def Answer.body : Answer → List Nat
  | .screenSize width height => [0, 0, width, height, 1, 0] ++ List.replicate (6 * (screens - 1)) 0
  | _ => []

/-- An answer as the bytes the device writes.  It has the command's fence. -/
def Answer.bytes (a : Answer) (fence : Option Nat) : List UInt8 :=
  bytesOf (header a.code fence ++ a.body)

/-- The device's configuration: whether the screen's size has changed since the driver last
said that it knows, a register that reads as 0, one screen, and nothing about 3D. -/
def configuration (changed : Bool) : List UInt8 := bytesOf [changed.toNat, 0, 1, 0]

/-- Whether the size still counts as changed after a write to the configuration: a 1 in the
register at 4 says that the driver knows.  No other write means anything. -/
def acknowledge (changed : Bool) (offset value : Nat) : Bool :=
  changed && !(offset == 4 && value.testBit 0)

end Odo.Spec.VirtioGpu
