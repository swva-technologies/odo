-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Windows.Spec
import tests.WordVectors

/-!
# Vectors for the windows on the screen

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  What the core says of one
window is worked out from `Place.Covers` and `Place.Shows` alone: which of them hold of the
pixel, and the first column to its right where that changes.
-/

open Odo.Spec.Windows WordVectors

/-- A place's word. -/
def word (p : Place) : UInt64 :=
  .ofNat (p.x + p.y * 2 ^ 16 + p.width * 2 ^ 32 + p.height * 2 ^ 48)

/-- What the pixel is to a window. -/
def part (p : Place) (x y : Nat) : Nat :=
  if p.Shows x y then 2 else if p.Covers x y then 1 else 0

/-- The core's answer for one window. -/
def looked (p : Place) (x y limit : Nat) : Nat :=
  let changes := [p.x - edge, p.x, p.x + p.width, p.x + p.width + edge].filter fun c =>
    x < c && c < limit && part p c y != part p x y
  let last := changes.foldl min limit
  part p x y * 2 ^ 16 + last +
    if p.Shows x y then (x - p.x) * 2 ^ 32 + (y - p.y) * 2 ^ 48 else 0

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [1280, 720] ++ [[319, 200], [320, 199], [320, 200], [4096, 4096], [4097, 4096],
      [4096, 4097]] do
    if let [width, height] := w then
      line 0 w (some (if Screen.Usable ⟨width.toNat, height.toNat⟩ then 1 else 0))
  for (width, height) in [(320, 200), (1280, 720), (4096, 4096)] do
    for w in around [100, 100, 640, 480] ++ around [0, 0, 5000, 5000] do
      if let [x, y, pictureWidth, pictureHeight] := w then
        line 1 ([.ofNat width, .ofNat height] ++ w) (some (word (Screen.place ⟨width, height⟩
          x.toNat y.toNat pictureWidth.toNat pictureHeight.toNat)).toNat)
  for width in [320, 1280, 4096] do
    for y in [0, 1, 22, 23, 24, 25, 4095] do
      line 2 [.ofNat width, .ofNat y] (some (width + if y < barHeight then 3 * 2 ^ 16 else 0))
  for p in [⟨4, 44, 1, 1⟩, ⟨100, 60, 64, 16⟩, ⟨4, 44, 4088, 4048⟩, ⟨4091, 4091, 1, 1⟩,
      ⟨700, 300, 640, 480⟩] do
    let near := fun starts : List Nat => (starts.flatMap fun a => [a - 1, a, a + 1]).eraseDups
    let columns := near [p.x - edge, p.x, p.x + p.width / 2, p.x + p.width, p.x + p.width + edge]
    let lines := near [p.y - titleHeight, p.y, p.y + p.height / 2, p.y + p.height,
      p.y + p.height + edge]
    for x in columns do
      for y in lines do
        for limit in 4096 :: columns do
          if x < limit && limit ≤ 4096 && y < 4096 then
            line 3 [.ofNat x, .ofNat y, .ofNat limit, word p] (some (looked p x y limit))
