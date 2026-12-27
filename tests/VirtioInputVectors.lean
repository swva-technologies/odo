-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioInput.Spec
import tests.WordVectors

/-!
# Vectors for the keyboard and pointer devices

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is a word of a
device's configuration, 1 an event as the device writes it, and 2 the question after a write.
A question is a number, `select + 256 * detail`.
-/

open Odo.Spec.VirtioInput WordVectors
open Odo.Spec.VirtioDevice (number)

/-- The two devices and their numbers. -/
def devices : List (Kind × UInt64) := [(.keyboard, 0), (.pointer, 1)]

/-- The question that a number stands for. -/
def asked (question : Nat) : Question := ⟨question % 256, question / 256 % 256⟩

/-- An event's word, or every bit if the device may not say it or there is none. -/
def written (kind : Kind) (type code value : UInt64) : Nat :=
  match Event.ofNumbers type.toNat code.toNat value.toNat with
  | .ok e => if kind.says e && value.toNat < 2 ^ 32 then number e.bytes 0 8 else 2 ^ 64 - 1
  | .error _ => 2 ^ 64 - 1

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for (kind, device) in devices do
    for select in [0, 1, 2, 3, 4, 0x10, 0x11, 0x12, 0x13, 0xff] do
      for detail in List.range 24 ++ [0x7f, 0xff] do
        let q := select + 256 * detail
        let space := configuration kind (asked q)
        for n in List.range 18 do
          if n < 7 || detail < 4 then
            line 0 [device, .ofNat q, .ofNat n] (some (number space (8 * n) 8))
    for code in (List.range 0x120).map UInt64.ofNat do
      for value in [0, 1, 2] do line 1 [device, 1, code, value] (some (written kind 1 code value))
    for type in [0, 1, 2, 3, 4, 0x11] do
      for code in [0, 1, 2, 6, 7, 8, 9, 30, 0x110, 0xffff] do
        for value in [0, 1, 2, 32767, 32768, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
            0x100000001] do
          line 1 [device, type, code, value] (some (written kind type code value))
  for q in [0, 0x0111, 0x1411, 0xffff] do
    for offset in [0, 1, 2, 7, 8, 256] do
      for size in [1, 2, 4, 8] do
        for value in [0, 1, 0x12, 0x1234, 0xffffffffffffffff] do
          let after := (asked q).write offset size value
          line 2 [.ofNat q, .ofNat offset, .ofNat size, .ofNat value]
            (some (after.select + 256 * after.detail))
