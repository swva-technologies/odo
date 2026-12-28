-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
import Odo.Socket.Spec
import tests.WordVectors

/-!
# Socket vectors

Prints inputs and the specification's answers, for `rust/odo-core-image`.  This file does not
import the core.
-/

open Odo.Spec.Socket Odo.Spec.VirtioDevice WordVectors

/-- A header by its words. -/
def bytesOf (words : List UInt64) : List UInt8 :=
  (words.flatMap fun word => encode 8 word.toNat).take socketHeader

/-- What becomes of a packet, as a number. -/
def code : Action → Nat
  | .refuse => 0
  | .drop => 1
  | .reset => 2
  | .pass receiver => receiver + 3

/-- Prints what becomes of a packet, unless its sender's place is no place. -/
def judged (w : List UInt64) : IO Unit := do
  if let [own, set, source, destination, kind, readable, writable] := w then
    if own.toNat < 2 ^ 32 then
      let bytes := (bytesOf [source, destination, 0, kind, 0, 0]).take readable.toNat
      line 1 w (some (code (action (set.toNat.testBit ·) own.toNat bytes readable.toNat
        writable.toNat)))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let kind := fun (operation type length : UInt64) => operation <<< 48 ||| type <<< 32 ||| length
  for w in around [1, 5, 4, 5, kind 5 1 100, 144, 0] do judged w
  for operation in List.range 10 do
    for type in [0, 1, 2] do
      for (length, readable) in [(0, 43), (0, 44), (0, 45), (1, 44), (1, 45), (2, 45), (65536, 65580)] do
        for destination in [0, 2, 3, 4, 5, 66, 67, 2 ^ 32 + 3] do
          for source in [4, 5] do
            judged ([1, 2 ^ 63 + 5, source, destination].map UInt64.ofNat ++
              [kind (.ofNat operation) type length, readable, 0])
  let mut seed : UInt64 := 1
  for n in List.range 200 do
    let mut drawn : List UInt64 := []
    for _ in List.range 8 do
      seed := seed * 6364136223846793005 + 1442695040888963407
      let high := seed >>> 32
      seed := seed * 6364136223846793005 + 1442695040888963407
      drawn := (high <<< 32 ||| seed >>> 32) :: drawn
    let [own, piece, source, destination, ports, kind, flags, taken] := drawn | continue
    let (own, piece, taken) := (own >>> 32, piece >>> 32, taken >>> 32)
    -- Some of them end a stream.
    let kind := if n % 3 = 0 then kind &&& 0xffffffffffff ||| 0x4000000000000 else kind
    let words := [source, destination, ports, kind, flags, taken]
    for reset in [0, 1] do
      let header := if reset = 1 then answered own.toNat (bytesOf words)
        else passed (bytesOf words) piece.toNat
      for k in List.range 6 do
        line 2 ([.ofNat k, own, .ofNat reset, piece] ++ words) (some (number header (8 * k) 8))
  for w in around [100, 144] do
    if let [left, writable] := w then
      if left.toNat < 2 ^ 32 then
        line 3 w (some ((piece left.toNat writable.toNat).elim 0 (· + 1)))
