-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The display device: the core

The code that runs.  It reads no memory.  The Rust face passes in the words of a command,
which are the device's one copy of them, and the numbers of the picture that it names.

Two numbers of 32 bits are one word here, as they lie in a command: a size is a width and,
in the upper half, a height; a corner is a column and a line.
`Odo.Refinement.Display` states the loop that the face runs over the pieces of a picture's
memory and proves that it copies the bytes that `Odo.Spec.Display` says.
-/

namespace Odo.Core.Display

/-- The smaller word. -/
@[inline] def least (a b : UInt64) : UInt64 := if a < b then a else b

/-- The lower number of a word. -/
@[inline] def low (word : UInt64) : UInt64 := word &&& 0xffffffff

/-- The upper number of a word. -/
@[inline] def high (word : UInt64) : UInt64 := word >>> 32

/-- `code` if neither number of the size is 0, or the answer that says that a parameter is bad. -/
@[inline] def sized (size code : UInt64) : UInt64 :=
  if low size == 0 || high size == 0 then 0x1205 else code

/-- `next` if the picture's number is not 0, or the answer that says that there is no such
picture. -/
@[inline] def named (picture next : UInt64) : UInt64 := if picture == 0 then 0x1203 else next

/-- What a command of `length` bytes is: its number, or 0x203 for one that shows nothing, or the
number of the answer that refuses it, which is 0x1200 or more.  `queue` is 0 for the queue of
pictures and 1 for the pointer's.  `kind` is the header's first word, and the others are those
after the header, which mean nothing past the length. -/
@[export odo_core_display_command]
def command (queue length kind a b c d : UInt64) : UInt64 :=
  if length < 24 || 2 ≤ high kind then 0x1200
  else
    let code := low kind
    if queue != 0 then
      if code != 0x300 && code != 0x301 || length < 56 then 0x1200
      else if low a != 0 then 0x1202 else code
    else if code == 0x100 then code
    else if code == 0x101 then
      if length < 40 then 0x1200
      else if high a != 1 && high a != 2 then 0x1205
      else named (low a) (sized b code)
    else if code == 0x103 then
      if length < 48 then 0x1200
      else if low c != 0 then 0x1202
      else if high c == 0 then 0x203 else sized b code
    else if code == 0x104 then
      if length < 48 then 0x1200 else named (low c) (sized b code)
    else if code == 0x105 then
      if length < 56 then 0x1200 else named (low d) (sized b code)
    else if code == 0x102 || code == 0x107 then
      if length < 32 then 0x1200 else named (low a) code
    else if code == 0x106 then
      if length < 32 then 0x1200 else named (low a) (if high a == 0 then 0x1205 else code)
    else 0x1200

/-- 1 if the driver waits to see a command's fence again, 0 if not. -/
@[export odo_core_display_fenced]
def fenced (length kind : UInt64) : UInt64 := if length < 24 then 0 else high kind &&& 1

/-- 1 if a picture of this size is within a slot of `room` bytes, 0 if not. -/
@[export odo_core_display_fits]
def fits (room size : UInt64) : UInt64 := if high size ≤ (room >>> 2) / low size then 1 else 0

/-- 1 if a part is wholly in a picture of this size, 0 if not. -/
@[export odo_core_display_has]
def has (size corner extent : UInt64) : UInt64 :=
  if low corner + low extent ≤ low size && high corner + high extent ≤ high size then 1 else 0

/-- Where a part's first byte is in the picture's slot. -/
@[export odo_core_display_target]
def target (size corner : UInt64) : UInt64 := (high corner * low size + low corner) * 4

/-- Where a part ends in the guest's memory for the picture, which has `total` bytes, or 0 if it
does not end there. -/
@[export odo_core_display_last]
def last (size extent offset total : UInt64) : UInt64 :=
  let bytes := ((high extent - 1) * low size + low extent) * 4
  if offset ≤ total && bytes ≤ total - offset then offset + bytes else 0

/-- How many bytes of a part follow one another: a line's, or all if its lines are whole. -/
@[export odo_core_display_stretch]
def stretch (size extent : UInt64) : UInt64 :=
  if low extent == low size then high extent * low size * 4 else low extent * 4

/-- How many bytes to copy at once from the place `position` on: up to the end of the stretch
or of the piece, or 0 if it is not in the piece. -/
@[export odo_core_display_run]
def run (position stretchEnd pieceEnd : UInt64) : UInt64 :=
  if pieceEnd ≤ position then 0 else least stretchEnd pieceEnd - position

end Odo.Core.Display
