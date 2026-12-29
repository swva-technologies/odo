-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioDevice.Spec
import tests.WordVectors

/-!
# Virtio device vectors

Prints inputs and the specification's answers, for `rust/odo-core-image`.  This file does not
import the core.  Function 0 is a read of a disk's configuration, given by the offset, the
width and the four limits, 1 is what a disk does with a request, 2 what a network device does with a
chain that its driver sends, given by the header's first 8 bytes and how many bytes there are to read
and to write, 3 is whether a frame fits in a chain that its driver gave to receive one, 4 a read of
a network device's configuration, given by the offset, the width, the address and the longest
packet, 5 one of a console's, given by the offset, the width, the columns and the rows, and 6 one of a
socket device's, given by the offset, the width and the number of its guest.
-/

open Odo.Spec.VirtioDevice WordVectors
open Odo.Spec.Decode (Width)

/-- The word for what a disk does.  The sector and the length are the request's own. -/
def answerWord : BlockAction → Nat
  | .refuse => 0
  | .read .. => 1
  | .write .. => 2
  | .flush => 3
  | .name => 4
  | .answer .failed => 5
  | .answer _ => 6

/-- What a disk does with a request whose header is these two words. -/
def answer (capacity kind sector readable writable : UInt64) : Nat :=
  let header := encode 8 kind.toNat ++ encode 8 sector.toNat
  answerWord (blockAction capacity.toNat (header.take readable.toNat) readable.toNat
    writable.toNat)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let limits : List BlockLimits := [⟨0x1122334455667788, 0x99aabbcc, 0xddeeff01, 0x23456789⟩,
    ⟨2048, 4096, 126, 512⟩, ⟨2 ^ 64 - 1, 2 ^ 32 - 1, 0, 2 ^ 32 - 1⟩]
  for l in limits do
    let space := blockConfiguration l
    for width in [Width.byte, .half, .word, .double] do
      for n in List.range 40 do
        let offset := n * width.bytes
        line 0 ([offset, width.bytes, l.capacity, l.bufferLimit, l.bufferCount, l.blockSize].map
          UInt64.ofNat) (some (readConfiguration space offset width))
  -- A read, a write and a name that are allowed, and what is near them.
  for w in around [2048, 0, 2040, 16, 4097] ++ around [2048, 1, 2040, 4112, 1] ++
      around [2048, 8, 0, 16, 21] ++
      -- The most that one request moves, and a sector more.
      [longestTransfer, longestTransfer + 512].flatMap (fun most =>
        around [2 ^ 40, 0, 7, 16, .ofNat (most + 1)] ++ around [2 ^ 40, 1, 7, .ofNat (most + 16), 1]) do
    if let [capacity, kind, sector, readable, writable] := w then
      line 1 w (some (answer capacity kind sector readable writable))
  -- Every kind, with a high half that means nothing.
  for kind in List.range 32 do
    for high in [0, 2 ^ 32, 2 ^ 63] do
      for writable in [0, 1, 21, 22, 513] do
        for readable in [0, 15, 16, 17, 528] do
          let w := [1, kind + high, 0, readable, writable].map UInt64.ofNat
          line 1 w (some (answer 1 (.ofNat (kind + high)) 0 (.ofNat readable) (.ofNat writable)))
  -- Two frames of the least and the greatest length, and what is near them.
  let sent := fun (header readable writable : UInt64) =>
    let bytes := encode 8 header.toNat ++ encode 4 0
    match networkAction (bytes.take readable.toNat) readable.toNat writable.toNat with
    | .refuse => 0
    | .drop => 1
    | .send length => length
  for w in around [0, 26, 0] ++ around [0xffff0000, 1530, 0] ++ around [0x100, 60, 0] do
    if let [header, readable, writable] := w then
      line 2 w (some (sent header readable writable))
  for w in around [1530, 1518] ++ around [12, 0] do
    if let [writable, length] := w then
      line 3 w (some (networkFits writable.toNat length.toNat).toNat)
  for (address, mtu) in [(0x0100006f6402, 1500), (2 ^ 48 - 1, 2 ^ 16 - 1),
      (0x060504030201, 0x807)] do
    let space := networkConfiguration (encode 6 address) true mtu
    for width in [Width.byte, .half, .word, .double] do
      for n in List.range 24 do
        let offset := n * width.bytes
        line 4 ([offset, width.bytes, address, mtu].map UInt64.ofNat)
          (some (readConfiguration space offset width))
  for (columns, rows) in [(80, 24), (2 ^ 16 - 1, 0x0102), (0x0304, 2 ^ 16 - 1)] do
    let space := consoleConfiguration columns rows
    for width in [Width.byte, .half, .word, .double] do
      for n in List.range 24 do
        let offset := n * width.bytes
        line 5 ([offset, width.bytes, columns, rows].map UInt64.ofNat)
          (some (readConfiguration space offset width))
  for guest in [3, 34, 0x0807060504030201] do
    for width in [Width.byte, .half, .word, .double] do
      for n in List.range 24 do
        let offset := n * width.bytes
        line 6 ([offset, width.bytes, guest].map UInt64.ofNat)
          (some (readConfiguration (socketConfiguration guest) offset width))
