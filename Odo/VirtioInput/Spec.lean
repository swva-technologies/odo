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
# The keyboard and pointer devices: specification

What a `virtio-input` device tells a guest's driver of itself, and the events it sends
(Virtual I/O Device 1.2, section 5.8).  Types and codes are those of Linux's
`input-event-codes.h`, which the standard refers to.

**Two devices.**  A keyboard has keys.  A pointer has three buttons and two wheels, and says
where it is and not how far it moved, because the window that it is in belongs to Odo's
desktop.

**What a device never hears.**  The queue from the guest is for lights and sounds.  Neither
device says that it has any, so what comes there means nothing, and a guest has no way to
reach another through a keyboard's lights.

**Repeats.**  A device says when a key goes down and when it goes up.  The guest repeats a
key that is held by itself.
-/

namespace Odo.Spec.VirtioInput

open Odo.Spec.VirtioDevice (number encode)

/-- Which device. -/
inductive Kind where
  /-- Keys. -/
  | keyboard
  /-- A place, buttons and wheels. -/
  | pointer
  deriving DecidableEq, Repr

/-- What a device says. -/
inductive Event where
  /-- The events since the last of these belong together. -/
  | report
  /-- A key or a button went down or up. -/
  | key (code : Nat) (down : Bool)
  /-- The pointer is so far from the left. -/
  | across (place : Nat)
  /-- The pointer is so far from the top. -/
  | downwards (place : Nat)
  /-- A wheel turned: away from the user, or to the right if it is `sideways`. -/
  | wheel (sideways : Bool) (steps : Int)
  deriving DecidableEq, Repr

/-- The last place across and down. -/
def lastPlace : Nat := 32767

/-- Whether a code is a key's.  Codes from 249 to 255 have no key. -/
def isKey (code : Nat) : Bool := decide (1 ≤ code ∧ code ≤ 248)

/-- Whether a code is a button's: left, right and middle. -/
def isButton (code : Nat) : Bool := decide (0x110 ≤ code ∧ code ≤ 0x112)

/-- Whether a device may say this. -/
def Kind.says : Kind → Event → Bool
  | _, .report => true
  | .keyboard, .key code _ => isKey code
  | .pointer, .key code _ => isButton code
  | .pointer, .across place | .pointer, .downwards place => decide (place ≤ lastPlace)
  | .pointer, .wheel _ steps => decide (-(2 ^ 31) ≤ steps ∧ steps < 2 ^ 31)
  | .keyboard, _ => false

/-! ## Events as bytes -/

/-- An event's type. -/
def Event.type : Event → Nat
  | .report => 0
  | .key .. => 1
  | .wheel .. => 2
  | .across _ | .downwards _ => 3

/-- An event's code. -/
def Event.code : Event → Nat
  | .report | .across _ => 0
  | .key code _ => code
  | .downwards _ => 1
  | .wheel sideways _ => if sideways then 6 else 8

/-- An event's value, in 32 bits. -/
def Event.value : Event → Nat
  | .report => 0
  | .key _ down => down.toNat
  | .across place | .downwards place => place
  | .wheel _ steps => (steps % 2 ^ 32).toNat

/-- The bytes in an event. -/
def eventSize : Nat := 8

/-- An event as the device writes it. -/
def Event.bytes (e : Event) : List UInt8 := encode 2 e.type ++ encode 2 e.code ++ encode 4 e.value

/-- Why bytes are no event of a device. -/
inductive Refusal where
  /-- There are not as many bytes as an event has. -/
  | length
  /-- No such type, or no such code of that type. -/
  | unknown
  /-- The value means nothing for that code. -/
  | value
  /-- It is an event, but not one that this device has. -/
  | notItsOwn
  deriving DecidableEq, Repr

/-- The event of a type, a code and a value. -/
def Event.ofNumbers (type code value : Nat) : Except Refusal Event :=
  match type, code with
  | 0, 0 => if value = 0 then .ok .report else .error .value
  | 1, _ =>
    match value with
    | 0 => .ok (.key code false)
    | 1 => .ok (.key code true)
    | _ => .error .value
  | 2, 6 => .ok (.wheel true (signed value))
  | 2, 8 => .ok (.wheel false (signed value))
  | 3, 0 => .ok (.across value)
  | 3, 1 => .ok (.downwards value)
  | _, _ => .error .unknown
where
  /-- The number that 32 bits stand for. -/
  signed (value : Nat) : Int := if value < 2 ^ 31 then value else value - 2 ^ 32

/-- The event that some bytes stand for, if a device of this kind may say it. -/
def parse (kind : Kind) (bytes : List UInt8) : Except Refusal Event :=
  if bytes.length ≠ eventSize then .error .length
  else match Event.ofNumbers (number bytes 0 2) (number bytes 2 2) (number bytes 4 4) with
    | .error why => .error why
    | .ok e => if kind.says e then .ok e else .error .notItsOwn

/-! ## Configuration -/

/-- Bit `code` of the bitmap is whether `has code`. -/
def bitmap (count : Nat) (has : Nat → Bool) : List UInt8 :=
  (List.range count).map fun i =>
    UInt8.ofNat <| (List.range 8).foldl (fun sum b => sum + (has (8 * i + b)).toNat * 2 ^ b) 0

/-- Whether a bitmap has a bit; those past its end are not set. -/
def isSet (map : List UInt8) (code : Nat) : Bool :=
  (map[code / 8]?.getD 0).toNat.testBit (code % 8)

/-- A device's name. -/
def Kind.name : Kind → List UInt8
  | .keyboard => ascii ['O', 'd', 'o', ' ', 'k', 'e', 'y', 'b', 'o', 'a', 'r', 'd']
  | .pointer => ascii ['O', 'd', 'o', ' ', 'p', 'o', 'i', 'n', 't', 'e', 'r']
where
  /-- Characters as bytes. -/
  ascii (text : List Char) : List UInt8 := text.map fun c => UInt8.ofNat c.toNat

/-- What a device answers to a question of its driver: what `select` and `detail` ask for.
Nothing is the answer to every question it does not know.

| `select` | Question |
|---|---|
| 1 | its name |
| 3 | its bus, maker, product and version: a virtual bus, and numbers of no maker |
| `0x11` | which codes of the type `detail` it has, as a bitmap |
| `0x12` | the least and the last place on the axis `detail` |
-/
def Kind.answer (kind : Kind) (select detail : Nat) : List UInt8 :=
  match kind, select, detail with
  | _, 0x01, 0 => kind.name
  | _, 0x03, 0 => encode 2 6 ++ encode 2 0 ++ encode 2 (if kind = .keyboard then 1 else 2) ++ encode 2 1
  | .keyboard, 0x11, 1 => bitmap 32 isKey
  -- The guest is to repeat keys: it looks only at whether there is an answer.
  | .keyboard, 0x11, 0x14 => bitmap 1 fun code => decide (code ≤ 1)
  | .pointer, 0x11, 1 => bitmap 35 isButton
  | .pointer, 0x11, 2 => bitmap 2 fun code => code == 6 || code == 8
  | .pointer, 0x11, 3 => bitmap 1 fun code => decide (code ≤ 1)
  | .pointer, 0x12, 0 | .pointer, 0x12, 1 =>
    encode 4 0 ++ encode 4 lastPlace ++ encode 4 0 ++ encode 4 0 ++ encode 4 0
  | _, _, _ => []

/-- The question a driver has asked. -/
structure Question where
  /-- What about. -/
  select : Nat
  /-- Which of them. -/
  detail : Nat
  deriving DecidableEq, Repr

/-- The most bytes in an answer. -/
def longestAnswer : Nat := 128

/-- The device's configuration: the question, the answer's length, and the answer. -/
def configuration (kind : Kind) (q : Question) : List UInt8 :=
  let answer := kind.answer q.select q.detail
  [UInt8.ofNat q.select, UInt8.ofNat q.detail, UInt8.ofNat answer.length] ++ encode 5 0 ++
    answer ++ List.replicate (longestAnswer - answer.length) 0

/-- The question after a write to the configuration.  Only the first two bytes take one, a byte
at a time. -/
def Question.write (q : Question) (offset bytes value : Nat) : Question :=
  match offset, bytes with
  | 0, 1 => { q with select := value % 256 }
  | 1, 1 => { q with detail := value % 256 }
  | _, _ => q

end Odo.Spec.VirtioInput
