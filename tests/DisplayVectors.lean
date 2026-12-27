-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Display.Spec
import tests.WordVectors

/-!
# Vectors for the display device

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.
-/

open Odo.Spec.Display Odo.Spec.VirtioGpu WordVectors

/-- A word of two numbers. -/
def pair (lower upper : Nat) : UInt64 := .ofNat (lower + 2 ^ 32 * upper)

/-- The bytes of a command: `length` of those of its words, and zeros if it is longer. -/
def bytesFor (words : List UInt64) (length : Nat) : List UInt8 :=
  let all := words.flatMap fun w => Odo.Spec.VirtioDevice.encode 8 w.toNat
  (all ++ List.replicate (length - all.length) 0).take length

/-- What the core says that a command is. -/
def number (queue : Queue) (bytes : List UInt8) : Nat :=
  match parse queue bytes with
  | .ok .blank => 0x203
  | .ok c => c.code
  | .error why => why.code

/-- Prints a command of `length` bytes, whose words past them are zero, on both queues. -/
def command (length : Nat) (kind : UInt64) (body : List UInt64) : IO Unit := do
  let bytes := bytesFor (kind :: 0 :: 0 :: body) length
  let word := fun i => UInt64.ofNat (Odo.Spec.VirtioDevice.number bytes (8 * i) 8)
  for (queue, i) in [(Queue.control, 0), (Queue.cursor, 1)] do
    line 1 [i, .ofNat length, word 0, word 3, word 4, word 5, word 6] (some (number queue bytes))
  line 0 [.ofNat length, word 0] (some (fence? bytes).isSome.toNat)

/-- Prints what is asked of a part of a picture. -/
def part (width height : Nat) (r : Rectangle) (offsets totals : List Nat) : IO Unit := do
  let p : Picture := ⟨1, .opaque, width, height, []⟩
  let size := pair width height
  let corner := pair r.x r.y
  let extent := pair r.width r.height
  line 3 [size, corner, extent] (some (if p.Has r then 1 else 0))
  if p.Has r && 0 < r.width && 0 < r.height then
    line 4 [size, corner] (some (r.y * p.line + r.x * pixel))
    line 6 [size, extent] (some (if r.width = width then r.height * p.line else r.width * pixel))
    for offset in offsets do
      let last := p.sourceEnd r offset
      for total in totals ++ [last - 1, last, last + 1] do
        if offset < 2 ^ 64 && total < 2 ^ 64 then
          line 5 [size, extent, .ofNat offset, .ofNat total] (some (if last ≤ total then last else 0))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let codes := [0, 0xff] ++ (List.range 12).map (0x100 + ·) ++ [0x203, 0x2ff, 0x300, 0x301, 0x302,
    0x80000100, 0xffffffff]
  let bodies : List (List UInt64) := [[pair 1 1, pair 640 480, pair 0 1, pair 1 0],
    [pair 0 2, pair 1 1, pair 1 0, pair 0 1], [pair 7 3, pair 0 5, 0, 0], [pair 9 0, pair 5 0, 0, 0],
    [pair 0 7, pair 3 3, pair 5 5, pair 5 5], [0, 0, 0, 0], [~~~0, ~~~0, ~~~0, ~~~0]]
  for code in codes do
    for flags in [0, 1, 2, 3, 0x80000000] do
      for body in bodies do
        command 56 (pair code flags) body
    for body in bodies do
      for length in [0, 23, 24, 31, 32, 39, 40, 47, 48, 55, 57, 4096] do
        command length (pair code 1) body
  for room in [0, 4, 4096, 3686400, 2 ^ 64 - 1] do
    for width in [1, 2, 640, 1280, 65536, 2 ^ 32 - 1] do
      for height in [1, 2, 480, 719, 720, 721, 65536, 2 ^ 32 - 1] do
        line 2 [.ofNat room, pair width height] (some (if width * pixel * height ≤ room then 1 else 0))
  for r in [⟨0, 0, 640, 480⟩, ⟨0, 0, 640, 1⟩, ⟨0, 479, 640, 1⟩, ⟨1, 0, 639, 480⟩, ⟨1, 0, 640, 480⟩,
      ⟨0, 1, 640, 480⟩, ⟨17, 33, 100, 200⟩, ⟨639, 479, 1, 1⟩, ⟨640, 0, 1, 1⟩, ⟨0, 480, 1, 1⟩,
      ⟨2 ^ 32 - 1, 0, 1, 1⟩, ⟨0, 2 ^ 32 - 1, 1, 1⟩, ⟨0, 0, 2 ^ 32 - 1, 2 ^ 32 - 1⟩,
      ⟨2 ^ 32 - 1, 2 ^ 32 - 1, 2 ^ 32 - 1, 2 ^ 32 - 1⟩] do
    part 640 480 r [0, 4, 2560, 1228800, 2 ^ 63, 2 ^ 64 - 1] [0, 1228800, 2 ^ 64 - 1]
  -- A picture as wide or as high as a number can say.
  for r in [⟨0, 0, 2 ^ 32 - 1, 1⟩, ⟨2 ^ 32 - 2, 0, 1, 1⟩] do
    part (2 ^ 32 - 1) 1 r [0, 2 ^ 64 - 2 ^ 34, 2 ^ 64 - 1] [2 ^ 40]
  for r in [⟨0, 0, 1, 2 ^ 32 - 1⟩, ⟨0, 2 ^ 32 - 2, 1, 1⟩] do
    part 1 (2 ^ 32 - 1) r [0, 2 ^ 64 - 2 ^ 34, 2 ^ 64 - 1] [2 ^ 40]
  for w in around [0x5000, 0x5a00, 0x6000] do
    if let [position, stretchEnd, pieceEnd] := w then
      -- The face is always before the end of the stretch.
      if position < stretchEnd then
        line 7 w (some (min stretchEnd.toNat pieceEnd.toNat - position.toNat))
