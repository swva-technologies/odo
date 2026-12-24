-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Sha256

/-!
# Whole hashes

Messages of every length up to four blocks, and their hashes.  The build checks
the specification against the examples NIST publishes.  `main` prints the
messages with the specification's answers, for `rust/odo-core-image`, which
hashes them with the linked core.
-/

open Odo.Spec.Sha256

namespace WholeSha256Vectors

/-- The hash of a text. -/
def ofText (text : String) : List UInt32 := (digest text.toUTF8.toList).words

-- NIST's examples for SHA-256: one block, two blocks, and the empty message and
-- the 896-bit message of its other example files.
#guard ofText "abc" =
  [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
#guard ofText "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
  [0x248d6a61, 0xd20638b8, 0xe5c02693, 0x0c3e6039, 0xa33ce459, 0x64ff2167, 0xf6ecedd4, 0x19db06c1]
#guard ofText "" =
  [0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855]
#guard ofText ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
    "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
  [0xcf5b16a7, 0x78af8380, 0x036ce59e, 0x7b049237, 0x0b249b11, 0xe8f07a51, 0xafac4503, 0x7afee9d1]

/-- Byte `i` of the message of `length` bytes. -/
def byteAt (length i : Nat) : UInt8 := UInt8.ofNat ((i * i + 7) * (length + 3) * 40503 / 64)

end WholeSha256Vectors

open WholeSha256Vectors in
/-- Entry point.  A line is the hash's four words as the manifest holds them,
then the message's bytes. -/
def main : IO Unit := do
  for length in List.range 257 do
    let message := (List.range length).map (byteAt length)
    let hash := digest message
    IO.println (" ".intercalate
      ((List.range 4).map (fun i => toString (hash.manifestWord i)) ++ message.map toString))
