-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude
import Odo.Spec.Decode

/-!
# Messages between Odo's programs: specification

What one program of Odo's says to another in a seLe4n message.  A virtual
machine's handler threads call its server (decision D9) to have a guest's
device access or power call carried out, and the server answers.  Any program
may send the console a trace record.  Who sent a message is not in it: the
kernel says that, by the badge.

A message is the kernel's message-info word, whose label names the kind and
whose length counts the words in use, and at most four words.  Every field has
a word to itself.  A receiver refuses a message that is not exactly what
`encode` writes, and ignores the words past its length.

`message_roundTrip` says that a receiver gets what was sent, and
`decode_canonical` that nothing else is accepted.
-/

namespace Odo.Spec.Message

open Odo.Spec.Decode (Width)

/-- A message. -/
inductive Message where
  /-- Carry out a guest's access to a device register: its address, its width,
  whether it writes, and the value written (0 for a read). -/
  | access (address : UInt64) (width : Width) (write : Bool) (value : UInt64)
  /-- Carry out a guest's power call: its first four registers. -/
  | power (function first second third : UInt64)
  /-- It was done, with this result (0 where there is none). -/
  | done (value : UInt64)
  /-- It was refused. -/
  | refused (error : OdoError)
  /-- Something happened: a number for what, and three words about it. -/
  | trace (event first second third : UInt64)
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

/-- How many words each kind of message has. -/
def words (kind : Nat) : Nat := if kind = 1 ∨ kind = 2 ∨ kind = 5 then 4 else 1

/-- The message-info word of a kind: the label in bits 63:12, no capabilities
in bits 11:7, the length in bits 6:0. -/
def info (kind : Nat) : UInt64 := UInt64.ofNat (kind * 2 ^ 12 + words kind)

/-- Whether a value fits an access of that width. -/
def fits (width : Width) (value : UInt64) : Bool := decide (value.toNat < 2 ^ (8 * width.bytes))

/-- What a sender must respect: a value written fits its access, and a read
carries none. -/
def Message.Valid : Message → Prop
  | .access _ width write value => if write then fits width value = true else value = 0
  | _ => True

/-- The frame that carries a message. -/
def encode (m : Message) : Frame :=
  match m with
  | .access address width write value =>
    ⟨info 1, address, UInt64.ofNat width.bytes, if write then 1 else 0, value⟩
  | .power function first second third => ⟨info 2, function, first, second, third⟩
  | .done value => ⟨info 3, value, 0, 0, 0⟩
  | .refused error => ⟨info 4, error.code.toUInt64, 0, 0, 0⟩
  | .trace event first second third => ⟨info 5, event, first, second, third⟩

/-- The width of that many bytes. -/
def width? (bytes : UInt64) : Option Width :=
  if bytes = 1 then some .byte
  else if bytes = 2 then some .half
  else if bytes = 4 then some .word
  else if bytes = 8 then some .double
  else none

/-- The error with that code. -/
def error? (code : UInt64) : Option OdoError :=
  if code = 1 then some .misaligned
  else if code = 2 then some .invalidRange
  else if code = 3 then some .overlap
  else if code = 4 then some .capacityExhausted
  else if code = 5 then some .notFound
  else none

/-- The access a frame describes, if its fields are in range. -/
def access? (f : Frame) : Option Message :=
  match width? f.second with
  | none => none
  | some width =>
    if f.third = 1 ∧ fits width f.fourth = true then some (.access f.first width true f.fourth)
    else if f.third = 0 ∧ f.fourth = 0 then some (.access f.first width false 0)
    else none

/-- Reads a frame, or refuses it. -/
def decode (f : Frame) : Option Message :=
  if f.info = info 1 then access? f
  else if f.info = info 2 then some (.power f.first f.second f.third f.fourth)
  else if f.info = info 3 then some (.done f.first)
  else if f.info = info 4 then (error? f.first).map .refused
  else if f.info = info 5 then some (.trace f.first f.second f.third f.fourth)
  else none

/-- Two frames that a receiver cannot tell apart: they agree on every word in
use. -/
def Frame.Same (kind : Nat) (f g : Frame) : Prop :=
  f.info = g.info ∧ f.first = g.first ∧
    (words kind = 4 → f.second = g.second ∧ f.third = g.third ∧ f.fourth = g.fourth)

/-- **Round trip.**  A receiver gets every message a sender may send. -/
theorem message_roundTrip {m : Message} (h : m.Valid) : decode (encode m) = some m := by
  have i2 : ¬ info 2 = info 1 := by decide
  have i3 : ¬ info 3 = info 1 ∧ ¬ info 3 = info 2 := by decide
  have i4 : ¬ info 4 = info 1 ∧ ¬ info 4 = info 2 ∧ ¬ info 4 = info 3 := by decide
  have i5 : ¬ info 5 = info 1 ∧ ¬ info 5 = info 2 ∧ ¬ info 5 = info 3 ∧ ¬ info 5 = info 4 := by
    decide
  cases m with
  | access address width write value =>
    have hw : width? (UInt64.ofNat width.bytes) = some width := by cases width <;> decide
    cases write
    · have hv : value = 0 := h
      simp [decode, encode, access?, hw, hv]
    · have hv : fits width value = true := h
      simp [decode, encode, access?, hw, hv]
  | power => simp [decode, encode, i2]
  | done => simp [decode, encode, i3]
  | refused e =>
    have he : error? (e.code.toUInt64) = some e := by cases e <;> decide
    simp [decode, encode, i4, he]
  | trace => simp [decode, encode, i5]

/-- **Canonical form.**  A frame is accepted only if it is, in every word in
use, the one frame that carries a message a sender may send. -/
theorem decode_canonical {f : Frame} {m : Message} (h : decode f = some m) :
    m.Valid ∧ (encode m).Same m.kind f := by
  unfold decode at h
  split at h
  · rename_i hi
    unfold access? at h
    split at h
    · cases h
    · rename_i width hw
      have hb : UInt64.ofNat width.bytes = f.second := by
        unfold width? at hw
        repeat' split at hw
        all_goals first | (cases hw; rename_i he; rw [he]; rfl) | cases hw
      split at h
      · rename_i hc
        cases h
        exact ⟨hc.2, hi.symm, rfl, fun _ => ⟨hb, hc.1.symm, rfl⟩⟩
      · split at h
        · rename_i hc
          cases h
          exact ⟨rfl, hi.symm, rfl, fun _ => ⟨hb, hc.1.symm, hc.2.symm⟩⟩
        · cases h
  · split at h
    · rename_i hi
      cases h
      exact ⟨trivial, hi.symm, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · split at h
      · rename_i hi
        cases h
        exact ⟨trivial, hi.symm, rfl, fun hn => absurd (show (1 : Nat) = 4 from hn) (by decide)⟩
      · split at h
        · rename_i hi
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
          have hc : e.code.toUInt64 = f.first := by
            unfold error? at he
            repeat' split at he
            all_goals first | (cases he; rename_i hf; rw [hf]; rfl) | cases he
          exact ⟨trivial, hi.symm, hc, fun hn => absurd (show (1 : Nat) = 4 from hn) (by decide)⟩
        · split at h
          · rename_i hi
            cases h
            exact ⟨trivial, hi.symm, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
          · cases h

end Odo.Spec.Message
