-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioInput.Spec

/-!
# Whole input device vectors

Prints what a driver writes to the configuration of a keyboard or a pointer and what it then
reads, for `rust/odo-core-image`.  This file does not import the core.  A line is decimal
numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | 0 for a keyboard and 1 for a pointer: a new device |
| 1 | a write: its offset, its bytes and its value |
| 2 | a read: its offset, its bytes and the answer |
-/

open Odo.Spec.VirtioInput
open Odo.Spec.VirtioDevice (readConfiguration)
open Odo.Spec.Decode (Width)

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for (kind, device) in [(Kind.keyboard, 0), (Kind.pointer, 1)] do
    say [0, device]
    let mut question : Question := ⟨0, 0⟩
    for (select, detail) in [(1, 0), (3, 0), (0x10, 0), (0x11, 1), (0x11, 2), (0x11, 3), (0x11, 0x14),
        (0x12, 0), (0x12, 1), (0x12, 2), (0, 0)] do
      -- Linux writes the question a byte at a time; a wider write changes nothing.
      for (offset, bytes, value) in [(0, 1, select + 0x100), (0, 2, 0xffff), (1, 1, detail),
          (2, 1, 0xff), (8, 1, 0xff)] do
        say [1, offset, bytes, value]
        question := question.write offset bytes value
      let space := configuration kind question
      for width in [Width.byte, .half, .word, .double] do
        for n in List.range (144 / width.bytes) do
          let offset := n * width.bytes
          if width ≠ .byte || offset < 48 then
            say [2, offset, width.bytes, readConfiguration space offset width]
