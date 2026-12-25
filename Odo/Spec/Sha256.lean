-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# SHA-256

The hash function of FIPS 180-4, for messages that are whole bytes.  Section
numbers are that document's.  Odo has no other cryptography (decision D13): the
manifest names each image by its hash, and an image that hashes to anything else
is not used.

`constants_eq_cubeRoots` and `initial_eq_squareRoots` check the two tables
against the way the standard defines them, so no digit rests on copying.
-/

namespace Odo.Spec.Sha256

/-! ## Functions (sections 3.2 and 4.1.2) -/

/-- `x` rotated right by `n`, for `n` from 1 to 31. -/
@[inline] def rotr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

/-- Each bit of `x` chooses a bit of `y` or of `z`. -/
@[inline] def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

/-- Each bit is the majority of three. -/
@[inline] def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The function `Σ₀`. -/
@[inline] def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- The function `Σ₁`. -/
@[inline] def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- The function `σ₀`. -/
@[inline] def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3

/-- The function `σ₁`. -/
@[inline] def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ x >>> 10

/-! ## Constants (sections 4.2.2 and 5.3.3) -/

/-- The constant of each round. -/
def constants : List UInt32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight working variables, and the eight words of a hash value. -/
structure State where
  /-- The first word. -/
  a : UInt32
  /-- The second word. -/
  b : UInt32
  /-- The third word. -/
  c : UInt32
  /-- The fourth word. -/
  d : UInt32
  /-- The fifth word. -/
  e : UInt32
  /-- The sixth word. -/
  f : UInt32
  /-- The seventh word. -/
  g : UInt32
  /-- The eighth word. -/
  h : UInt32
  deriving DecidableEq, Repr

/-- The words in order. -/
def State.words (s : State) : List UInt32 := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

/-- The hash value every message starts from. -/
def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- The primes below `n`. -/
def primesBelow (n : Nat) : List Nat :=
  (List.range n).filter fun p => 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-- The round constants are the first 32 bits of the fractional parts of the
cube roots of the first 64 primes: `n` is `2 ^ 32` times the root of `p`,
rounded down, for the whole part `n / 2 ^ 32`. -/
theorem constants_eq_cubeRoots :
    (primesBelow 312).length = 64 ∧ constants.length = 64 ∧
      ((primesBelow 312).zip constants).all (fun (p, k) => (List.range 7).any fun whole =>
        let n := whole * 2 ^ 32 + k.toNat
        n ^ 3 ≤ p * 2 ^ 96 ∧ p * 2 ^ 96 < (n + 1) ^ 3) = true := by
  decide +kernel

/-- The initial hash value is the first 32 bits of the fractional parts of the
square roots of the first 8 primes. -/
theorem initial_eq_squareRoots :
    (primesBelow 20).length = 8 ∧
      ((primesBelow 20).zip initial.words).all (fun (p, k) => (List.range 5).any fun whole =>
        let n := whole * 2 ^ 32 + k.toNat
        n ^ 2 ≤ p * 2 ^ 64 ∧ p * 2 ^ 64 < (n + 1) ^ 2) = true := by
  decide +kernel

/-! ## Padding (sections 5.1.1 and 5.2.1) -/

/-- Byte `i` of the 8 that hold `n`, the highest first. -/
def lengthByte (n i : Nat) : UInt8 := UInt8.ofNat (n / 2 ^ (8 * (7 - i)))

/-- The message, a 1 bit, the fewest zeros that make whole blocks of 64 bytes,
and the message's length in bits, in 8 bytes. -/
def pad (message : List UInt8) : List UInt8 :=
  message ++ [0x80] ++ List.replicate ((119 - message.length % 64) % 64) 0 ++
    (List.range 8).map (lengthByte (8 * message.length))

/-- The 32-bit word whose first byte is at `at_`, the highest byte first. -/
def wordAt (bytes : List UInt8) (at_ : Nat) : UInt32 :=
  let byte := fun i => (bytes.getD (at_ + i) 0).toNat
  UInt32.ofNat (byte 0 * 2 ^ 24 + byte 1 * 2 ^ 16 + byte 2 * 2 ^ 8 + byte 3)

/-! ## The hash (section 6.2.2) -/

/-- The first `n` words of a block's schedule, from its 16 words. -/
def schedule (block : Nat → UInt32) : Nat → Array UInt32
  | 0 => #[]
  | t + 1 =>
    let w := schedule block t
    w.push (if t < 16 then block t else
      smallSigma1 (w.getD (t - 2) 0) + w.getD (t - 7) 0 + smallSigma0 (w.getD (t - 15) 0) +
        w.getD (t - 16) 0)

/-- One round, with its constant `k` and its word `w` of the schedule. -/
def round (s : State) (k w : UInt32) : State :=
  let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The words of two hash values added. -/
def State.add (s t : State) : State :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- The next hash value, from this one and a block. -/
def compress (s : State) (block : Nat → UInt32) : State :=
  let w := schedule block 64
  ((List.range 64).foldl (fun s t => round s (constants.getD t 0) (w.getD t 0)) s).add s

/-- The hash of a message. -/
def digest (message : List UInt8) : State :=
  let bytes := pad message
  (List.range (bytes.length / 64)).foldl
    (fun s i => compress s fun t => wordAt bytes (64 * i + 4 * t)) initial

/-- The 32 bytes of a hash, each word's highest byte first. -/
def State.bytes (s : State) : List UInt8 :=
  s.words.flatMap fun w => (List.range 4).map fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * (3 - i)))

/-- Word `i` of a hash as the manifest holds it: bytes `8 i` to `8 i + 7`, the
lowest first, as every word of the manifest is. -/
def State.manifestWord (s : State) (i : Nat) : UInt64 :=
  UInt64.ofNat (((s.bytes.drop (8 * i)).take 8).foldr (fun b n => b.toNat + 256 * n) 0)

/-! ## What the definitions give -/

/-- A schedule has as many words as were asked for. -/
theorem schedule_size (block : Nat → UInt32) (n : Nat) : (schedule block n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [schedule, ih]

/-- Word `t` of a schedule does not depend on how many words follow it. -/
theorem schedule_getD (block : Nat → UInt32) {t n : Nat} (h : t < n) :
    (schedule block n).getD t 0 = (schedule block (t + 1)).getD t 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : t = n
    · rw [e]
    · have hs := schedule_size block n
      rw [← ih (by omega)]
      conv => lhs; unfold schedule
      simp [Array.getElem?_push, hs, e]

/-- The schedule's words, as the standard gives them. -/
theorem schedule_word (block : Nat → UInt32) {t n : Nat} (h : t < n) :
    (schedule block n).getD t 0 =
      let w := fun t => (schedule block n).getD t 0
      if t < 16 then block t else
        smallSigma1 (w (t - 2)) + w (t - 7) + smallSigma0 (w (t - 15)) + w (t - 16) := by
  have hs := schedule_size block t
  rw [schedule_getD block h]
  conv => lhs; unfold schedule
  have he : ∀ i, 0 < i → 16 ≤ t → (schedule block n).getD (t - i) 0 =
      (schedule block t).getD (t - i) 0 := fun i hi ht => by
    rw [schedule_getD block (show t - i < n by omega),
      schedule_getD block (show t - i < t by omega)]
  by_cases h16 : t < 16
  · simp [h16, hs, Array.getElem_push]
  · simp only [h16, ite_false]
    rw [he 2 (by omega) (by omega), he 7 (by omega) (by omega), he 15 (by omega) (by omega),
      he 16 (by omega) (by omega)]
    simp [hs, Array.getElem_push]

/-- A padded message is whole blocks: one more than the message fills, or two
if the length does not fit after it. -/
theorem pad_length (m : List UInt8) :
    (pad m).length = 64 * (m.length / 64 + if m.length % 64 < 56 then 1 else 2) := by
  simp only [pad, List.length_append, List.length_replicate, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  split <;> omega

/-- Byte `k` of a padded message. -/
theorem pad_getD (m : List UInt8) (k : Nat) :
    (pad m).getD k 0 =
      if h : k < m.length then m[k]
      else if k = m.length then 0x80
      else if k < (pad m).length - 8 then 0
      else if k < (pad m).length then lengthByte (8 * m.length) (k + 8 - (pad m).length)
      else 0 := by
  have hl : (pad m).length = m.length + 1 + (119 - m.length % 64) % 64 + 8 := by
    simp only [pad, List.length_append, List.length_replicate, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
  rw [hl]
  generalize hz : (119 - m.length % 64) % 64 = z
  unfold pad
  rw [hz]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  by_cases h1 : k < m.length
  · simp [h1, show k < m.length + 1 + z by omega, show k < m.length + 1 by omega]
  by_cases h2 : k = m.length
  · simp [h2, show m.length < m.length + 1 + z by omega]
  by_cases h3 : k < m.length + 1 + z
  · simp [h1, h2, h3, show ¬ k < m.length + 1 by omega,
      show k - (m.length + 1) < z by omega]
  · by_cases h4 : k < m.length + 1 + z + 8
    · simp [h1, h2, h3, h4, List.getElem?_range (show k - (m.length + 1 + z) < 8 by omega),
        show k + 8 - (m.length + 1 + z + 8) = k - (m.length + 1 + z) by omega]
    · simp [h1, h2, h3, h4, show 8 ≤ k - (m.length + 1 + z) by omega]

end Odo.Spec.Sha256
