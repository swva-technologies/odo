-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# SHA-256: the core

The code that runs.  Two 32-bit words travel in one 64-bit word, the first in
its high half, so a function can return both words a round makes.  The hash value
is four such pairs: `a` with `e`, `b` with `f`, `c` with `g` and `d` with `h`.  A
round makes the new first pair and moves the others along.

`Odo.Refinement.Sha256` gives the loops around these functions and proves that
they compute the specification's hash.
-/

namespace Odo.Core.Sha256

/-- A pair, from its words. -/
@[inline] def pair (first second : UInt32) : UInt64 :=
  (first.toUInt64 <<< 32) + second.toUInt64

/-- A pair's first word. -/
@[inline] def first (p : UInt64) : UInt32 := (p >>> 32).toUInt32

/-- A pair's second word. -/
@[inline] def second (p : UInt64) : UInt32 := p.toUInt32

/-- `x` rotated right by `n`. -/
@[inline] def rotr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

/-- The constant of round `t`.  The compiler makes a table of it. -/
@[inline] def constant (t : UInt64) : UInt32 :=
  if t == 0 then 0x428a2f98 else if t == 1 then 0x71374491
  else if t == 2 then 0xb5c0fbcf else if t == 3 then 0xe9b5dba5
  else if t == 4 then 0x3956c25b else if t == 5 then 0x59f111f1
  else if t == 6 then 0x923f82a4 else if t == 7 then 0xab1c5ed5
  else if t == 8 then 0xd807aa98 else if t == 9 then 0x12835b01
  else if t == 10 then 0x243185be else if t == 11 then 0x550c7dc3
  else if t == 12 then 0x72be5d74 else if t == 13 then 0x80deb1fe
  else if t == 14 then 0x9bdc06a7 else if t == 15 then 0xc19bf174
  else if t == 16 then 0xe49b69c1 else if t == 17 then 0xefbe4786
  else if t == 18 then 0x0fc19dc6 else if t == 19 then 0x240ca1cc
  else if t == 20 then 0x2de92c6f else if t == 21 then 0x4a7484aa
  else if t == 22 then 0x5cb0a9dc else if t == 23 then 0x76f988da
  else if t == 24 then 0x983e5152 else if t == 25 then 0xa831c66d
  else if t == 26 then 0xb00327c8 else if t == 27 then 0xbf597fc7
  else if t == 28 then 0xc6e00bf3 else if t == 29 then 0xd5a79147
  else if t == 30 then 0x06ca6351 else if t == 31 then 0x14292967
  else if t == 32 then 0x27b70a85 else if t == 33 then 0x2e1b2138
  else if t == 34 then 0x4d2c6dfc else if t == 35 then 0x53380d13
  else if t == 36 then 0x650a7354 else if t == 37 then 0x766a0abb
  else if t == 38 then 0x81c2c92e else if t == 39 then 0x92722c85
  else if t == 40 then 0xa2bfe8a1 else if t == 41 then 0xa81a664b
  else if t == 42 then 0xc24b8b70 else if t == 43 then 0xc76c51a3
  else if t == 44 then 0xd192e819 else if t == 45 then 0xd6990624
  else if t == 46 then 0xf40e3585 else if t == 47 then 0x106aa070
  else if t == 48 then 0x19a4c116 else if t == 49 then 0x1e376c08
  else if t == 50 then 0x2748774c else if t == 51 then 0x34b0bcb5
  else if t == 52 then 0x391c0cb3 else if t == 53 then 0x4ed8aa4a
  else if t == 54 then 0x5b9cca4f else if t == 55 then 0x682e6ff3
  else if t == 56 then 0x748f82ee else if t == 57 then 0x78a5636f
  else if t == 58 then 0x84c87814 else if t == 59 then 0x8cc70208
  else if t == 60 then 0x90befffa else if t == 61 then 0xa4506ceb
  else if t == 62 then 0xbef9a3f7
  else 0xc67178f2

/-- The number of blocks of a message of `length` bytes once it is padded. -/
@[export odo_core_sha256_blocks]
def blocks (length : UInt64) : UInt64 :=
  (length >>> 6) + (if length &&& 63 < 56 then 1 else 2)

/-- Pair `index` of the padded message.  `word` is that pair of the message; it
may hold anything where the message has ended. -/
@[export odo_core_sha256_input]
def input (word index length : UInt64) : UInt64 :=
  if index < length >>> 3 then word
  else if index == length >>> 3 then
    -- The message's last bytes, a 1 bit and zeros.
    let free : UInt64 := 63 - ((length &&& (7 : UInt64)) <<< (3 : UInt64))
    (((word >>> 1 >>> free) <<< 1) + 1) <<< free
  else if index &&& 7 == 7 then length <<< 3
  else 0

/-- The next pair of the schedule, from the pairs 8, 7, 4, 3 and 1 before it. -/
@[export odo_core_sha256_expand]
def expand (p8 p7 p4 p3 p1 : UInt64) : UInt64 :=
  let sigma0 := fun x => rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3
  let sigma1 := fun x => rotr x 17 ^^^ rotr x 19 ^^^ x >>> 10
  pair (sigma1 (first p1) + second p4 + sigma0 (second p8) + first p8)
    (sigma1 (second p1) + first p3 + sigma0 (first p7) + second p8)

/-- Round `t` on the hash value's pairs, with the schedule's pair that holds
word `t`.  The answer is the new first pair. -/
@[export odo_core_sha256_round]
def round (ae bf cg dh t scheduled : UInt64) : UInt64 :=
  let a := first ae
  let b := first bf
  let c := first cg
  let e := second ae
  let f := second bf
  let g := second cg
  let w := if t &&& 1 == 0 then first scheduled else second scheduled
  let t1 := second dh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + (g ^^^ (e &&& (f ^^^ g))) +
    constant t + w
  let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ||| (c &&& (a ||| b)))
  pair (t1 + t2) (first dh + t1)

/-- Two pairs added, word by word. -/
@[export odo_core_sha256_add]
def add (p q : UInt64) : UInt64 := pair (first p + first q) (second p + second q)

/-- Pair `i` of the hash value every message starts from. -/
@[export odo_core_sha256_initial]
def initial (i : UInt64) : UInt64 :=
  if i == 0 then 0x6a09e667510e527f
  else if i == 1 then 0xbb67ae859b05688c
  else if i == 2 then 0x3c6ef3721f83d9ab
  else 0xa54ff53a5be0cd19

/-- A word's bytes in the opposite order. -/
@[inline] def reverse (w : UInt32) : UInt32 :=
  w <<< 24 + (w >>> 8) <<< 24 >>> 8 + (w >>> 16) <<< 24 >>> 16 + w >>> 24

/-- Two neighbouring words of the hash as the manifest holds them, from the
pairs they are in.  `half` is 0 for the pairs' first words and 1 for their
second. -/
@[export odo_core_sha256_output]
def output (p q half : UInt64) : UInt64 :=
  if half == 0 then pair (reverse (first q)) (reverse (first p))
  else pair (reverse (second q)) (reverse (second p))

end Odo.Core.Sha256
