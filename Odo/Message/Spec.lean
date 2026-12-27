-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Spec
import Odo.Prelude

/-!
# Messages between Odo's programs: specification

What one program of Odo's says to another in a seLe4n message.  A virtual
machine's handler threads call its server (decision D9) to have a guest's
device access or power call carried out, and the server answers.  Any program
may send the console a trace record.  Who sent a message is not in it: the
kernel says that, by the badge.

A message is four words.  seLe4n delivers a program's words and their number,
and always 0 as the label, so that no program can forge a fault message.  The
kind is therefore in the first word:

| Kind | First word, low half | High half | Then |
|---|---|---|---|
| access | 1 | the width in bytes, plus 256 for a write | address, value, 0 |
| power | 2 | the function | three arguments |
| done | 3 | 0 | result, 0, 0 |
| refused | 4 | the error's code | 0, 0, 0 |
| trace | 5 | the event | three words about it |

A receiver refuses a message that is not exactly what `encode` writes.
`message_roundTrip` says that it gets what was sent, and `decode_canonical`
that it accepts nothing else.  `Odo.System.delivered_frame` says that seLe4n
delivers a frame as it was sent.
-/

namespace Odo.Spec.Message

open Odo.Spec.Decode (Width)

/-- A message. -/
inductive Message where
  /-- Carry out a guest's access to a device register: its address, its width,
  whether it writes, and the value written (0 for a read). -/
  | access (address : UInt64) (width : Width) (write : Bool) (value : UInt64)
  /-- Carry out a guest's power call: the function its `W0` names, and its next
  three registers. -/
  | power (function : UInt32) (first second third : UInt64)
  /-- It was done, with this result (0 where there is none). -/
  | done (value : UInt64)
  /-- It was refused. -/
  | refused (error : OdoError)
  /-- Something happened: a number for what, and three words about it. -/
  | trace (event : UInt32) (first second third : UInt64)
  deriving DecidableEq, Repr

/-- What is sent and received. -/
structure Frame where
  /-- The kernel's message-info word. -/
  info : UInt64
  /-- The first word. -/
  first : UInt64
  /-- The second word. -/
  second : UInt64
  /-- The third word. -/
  third : UInt64
  /-- The fourth word. -/
  fourth : UInt64
  deriving DecidableEq, Repr

/-- The number that names a message's kind. -/
def Message.kind : Message → Nat
  | .access .. => 1
  | .power .. => 2
  | .done .. => 3
  | .refused .. => 4
  | .trace .. => 5

/-- What the high half of an access's first word says. -/
def direction (width : Width) (write : Bool) : Nat := width.bytes + if write then 256 else 0

/-- The high half of a message's first word. -/
def Message.detail : Message → Nat
  | .access _ width write _ => direction width write
  | .power function .. => function.toNat
  | .done _ => 0
  | .refused error => error.code.toNat
  | .trace event .. => event.toNat

/-- The message-info word of every message: four words, no capabilities and
the label 0. -/
def info : UInt64 := 4

/-- A first word, from its halves. -/
def pack (kind detail : Nat) : UInt64 := UInt64.ofNat (kind + detail * 2 ^ 32)

/-- Whether a value fits an access of that width. -/
def fits (width : Width) (value : UInt64) : Bool := decide (value.toNat < 2 ^ (8 * width.bytes))

/-- What a sender must respect: a value written fits its access, and a read
carries none. -/
def Message.Valid : Message → Prop
  | .access _ width write value => if write then fits width value = true else value = 0
  | _ => True

/-- The frame that carries a message. -/
def encode (m : Message) : Frame :=
  let head := pack m.kind m.detail
  match m with
  | .access address _ _ value => ⟨info, head, address, value, 0⟩
  | .power _ first second third => ⟨info, head, first, second, third⟩
  | .done value => ⟨info, head, value, 0, 0⟩
  | .refused _ => ⟨info, head, 0, 0, 0⟩
  | .trace _ first second third => ⟨info, head, first, second, third⟩

/-- The width and direction that the high half of a first word names. -/
def direction? (detail : Nat) : Option (Width × Bool) :=
  if detail = 1 then some (.byte, false)
  else if detail = 2 then some (.half, false)
  else if detail = 4 then some (.word, false)
  else if detail = 8 then some (.double, false)
  else if detail = 257 then some (.byte, true)
  else if detail = 258 then some (.half, true)
  else if detail = 260 then some (.word, true)
  else if detail = 264 then some (.double, true)
  else none

/-- The error with that code. -/
def error? (code : Nat) : Option OdoError :=
  if code = 1 then some .misaligned
  else if code = 2 then some .invalidRange
  else if code = 3 then some .overlap
  else if code = 4 then some .capacityExhausted
  else if code = 5 then some .notFound
  else none

/-- The message of that kind that the words describe, if their fields are in
range. -/
def read (kind detail : Nat) (second third fourth : UInt64) : Option Message :=
  if kind = 1 then
    match direction? detail with
    | none => none
    | some (width, write) =>
      if fourth = 0 ∧ (if write then fits width third = true else third = 0) then
        some (.access second width write third)
      else none
  else if kind = 2 then some (.power (UInt32.ofNat detail) second third fourth)
  else if kind = 3 then
    if detail = 0 ∧ third = 0 ∧ fourth = 0 then some (.done second) else none
  else if kind = 4 then
    if second = 0 ∧ third = 0 ∧ fourth = 0 then (error? detail).map .refused else none
  else if kind = 5 then some (.trace (UInt32.ofNat detail) second third fourth)
  else none

/-- Reads a frame, or refuses it. -/
def decode (f : Frame) : Option Message :=
  if f.info = info then
    read (f.first.toNat % 2 ^ 32) (f.first.toNat / 2 ^ 32) f.second f.third f.fourth
  else none

end Odo.Spec.Message
