-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import LeanGz.Encoder.Spec
import LeanGzAudit.SpecCopies
import Odo.KernelLoad.Spec

/-!
# Whole kernel loads

Makes small kernels, plain and as gzip members, and prints what the specification does
with each, for `rust/odo-core-image`.  This file does not import the cores.

`gzipRuns` compresses, so that matches are decoded too; `LeanGz.gzipStored` does not.
Neither is trusted: the answers are the specification's.  The build checks that each
case ends as its name says, so every refusal is among them.

A line is decimal numbers: the base and size of the region; the four words of the manifest's
hash; the file, as its length, a count of words and those words; the lengths of the initial
file system and the device tree; and the offset the kernel is unpacked to, or the region's
size if there is none.  Then 1, the address of each image, and the kernel, as the file was;
or 0 and the refusal's code.
-/

open Odo.Spec.GuestMem Odo.Spec.KernelLoad

-- Lean-gz's specification has no code, so that none can be linked in the place of its core.  These are copies for this test.
compile_specifications LeanGz.gunzip LeanGz.gzipStored LeanGz.numberOf
  wordAt headerOf peek unpack placeFor early settle load

namespace WholeKernelLoadVectors

/-! ## Kernels and files -/

/-- An `Image` of `length` bytes that asks for `size` bytes at `offset` from a 2 MiB
boundary.  After its header are `zeros` zeros, and then bytes that do not repeat. -/
def image (length : Nat) (offset : Nat := 0) (size : Nat := 0x1000) (zeros : Nat := 0) :
    List UInt8 :=
  let words := LeanGz.littleBytes 8 0x1400000091005a4d ++ LeanGz.littleBytes 8 offset ++
    LeanGz.littleBytes 8 size ++ LeanGz.littleBytes 8 10 ++ List.replicate 24 0 ++
    LeanGz.littleBytes 8 0x644d5241
  (words ++ List.replicate zeros 0 ++
    (List.range (length - 64 - zeros)).map fun i => UInt8.ofNat (i * i * 167 / 64 + i)).take length

/-- The bits of a code word, the highest first. -/
def code (width word : Nat) : LeanGz.Bits := (List.range width).reverse.map word.testBit

/-- Bytes in the fixed codes of DEFLATE: a run of zeros is one zero and then matches of 258
that repeat it, as far as those go. -/
partial def symbols : List UInt8 → LeanGz.Bits
  | [] => code 7 0
  | b :: rest =>
    let literal := if b < 144 then code 8 (0x30 + b.toNat) else code 9 (0x190 + b.toNat - 144)
    let rec runs (rest : List UInt8) : LeanGz.Bits :=
      if (rest.take 258) == List.replicate 258 0 then code 8 0xc5 ++ code 5 0 ++ runs (rest.drop 258)
      else symbols rest
    literal ++ if b == 0 then runs rest else symbols rest

/-- Bits as bytes, the last one filled with zeros. -/
partial def packed (bits : LeanGz.Bits) : List UInt8 :=
  if bits.isEmpty then [] else UInt8.ofNat (LeanGz.numberOf (bits.take 8)) :: packed (bits.drop 8)

/-- A gzip member with one block in the fixed codes. -/
def gzipRuns (bytes : List UInt8) : List UInt8 :=
  [0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255] ++ packed ([true, true, false] ++ symbols bytes) ++
    LeanGz.littleBytes 4 (LeanGz.crc32 bytes).toNat ++ LeanGz.littleBytes 4 bytes.length

/-- The hash of a file, as the manifest holds it. -/
def hashOf (file : List UInt8) : List UInt64 :=
  let digest := LeanSha256.Spec.digest file
  (List.range 4).map digest.word

/-! ## Cases -/

/-- What a loader is given. -/
structure Case where
  /-- The kernel's file. -/
  file : List UInt8
  /-- The hash the manifest holds for it. -/
  hash : List UInt64 := hashOf file
  /-- The region's base. -/
  base : UInt64 := 0x40000000
  /-- The region's size. -/
  size : UInt64 := 0x4000
  /-- The length of the initial file system. -/
  initramfs : UInt64 := 0
  /-- The length of the device tree. -/
  tree : UInt64 := 0

/-- The case's region. -/
def Case.ram (c : Case) : Region := ⟨⟨c.base⟩, c.size⟩

/-- The specification's answer. -/
def Case.answer (c : Case) : Except Refusal Loaded :=
  load c.ram c.hash c.file c.initramfs.toNat c.tree.toNat

/-- The case is accepted, and the kernel in RAM is this one. -/
def Case.gives (c : Case) (kernel : List UInt8) : Bool :=
  match c.answer with
  | .ok l => l.kernel == kernel
  | .error _ => false

/-- The case is refused for this reason. -/
def Case.refused (c : Case) (why : Refusal) : Bool :=
  match c.answer with
  | .ok _ => false
  | .error e => e == why

/-- A kernel shorter than a page, most of it after the first match. -/
def small : List UInt8 := image 700 (zeros := 300)

/-- One that fills a page. -/
def page : List UInt8 := image 0x1000 (zeros := 3000)

/-- One that is longer than the page it asks for. -/
def long : List UInt8 := image 0x1001 (zeros := 3000)

/-- Kernels that are accepted, with what must be in RAM. -/
def accepted : List (Case × List UInt8) :=
  [ ({ file := small }, small),
    ({ file := gzipRuns small }, small),
    ({ file := LeanGz.gzipStored small }, small),
    -- The header alone.
    ({ file := image 64 }, image 64),
    ({ file := gzipRuns (image 64) }, image 64),
    -- An offset, and a region that begins below a 2 MiB boundary.
    ({ file := image 700 (offset := 0x1234), size := 0x5000, initramfs := 5, tree := 9 },
      image 700 (offset := 0x1234)),
    ({ file := gzipRuns (image 700 (offset := 0x1234)), size := 0x5000, initramfs := 5, tree := 9 },
      image 700 (offset := 0x1234)),
    ({ file := gzipRuns (image 700 (offset := 0x804)), base := 0x401ff000, tree := 0x1000 },
      image 700 (offset := 0x804)),
    -- Exactly to the region's end.
    ({ file := page, size := 0x1000 }, page),
    ({ file := gzipRuns page, size := 0x1000 }, page),
    ({ file := gzipRuns (image 0xffc (offset := 0x1004) (size := 0xffc)), size := 0x2000 },
      image 0xffc (offset := 0x1004) (size := 0xffc)),
    -- Longer than its header asks for, so the others go a page further.
    ({ file := long, initramfs := 0x1000, tree := 0x1000 }, long),
    ({ file := gzipRuns long, initramfs := 0x1000, tree := 0x1000 }, long) ]

/-- Files that are refused, with the reason. -/
def refused : List (Case × Refusal) :=
  let member := gzipRuns small
  let last := member.length - 1
  [ ({ file := small, hash := hashOf page }, .wrongHash),
    ({ file := member, hash := hashOf small }, .wrongHash),
    ({ file := member, hash := (hashOf member).set 3 0 }, .wrongHash),
    ({ file := member.take 60 }, .gzip .truncated),
    ({ file := member.take last }, .gzip .truncated),
    ({ file := member.take 2 }, .gzip .truncated),
    ({ file := member.set 2 7 }, .gzip .badHeader),
    ({ file := member.set 10 7 }, .gzip .badBlockType),
    ({ file := (LeanGz.gzipStored small).set 13 0 }, .gzip .badStoredLength),
    ({ file := member.set (last - 7) (member.getD (last - 7) 0 + 1) }, .gzip .wrongChecksum),
    ({ file := member.set last 1 }, .gzip .wrongLength),
    ({ file := member ++ [0] }, .trailingBytes),
    ({ file := member ++ gzipRuns small }, .trailingBytes),
    ({ file := LeanGz.gzipStored small ++ [0x1f] }, .trailingBytes),
    ({ file := [] }, .tooShort),
    ({ file := small.take 63 }, .tooShort),
    ({ file := gzipRuns (small.take 63) }, .tooShort),
    ({ file := gzipRuns [] }, .tooShort),
    -- A byte too long for the region, which the header does not say.
    ({ file := long, size := 0x1000 }, .image .doesNotFit),
    ({ file := gzipRuns long, size := 0x1000 }, .gzip .outputFull),
    ({ file := LeanGz.gzipStored long, size := 0x1000 }, .gzip .outputFull),
    -- It fits, and what comes after it does not.
    ({ file := long, size := 0x2000, initramfs := 1 }, .image .doesNotFit),
    ({ file := gzipRuns long, size := 0x2000, initramfs := 1 }, .image .doesNotFit),
    ({ file := gzipRuns small, size := 0x2000, tree := 0x1001 }, .image .doesNotFit),
    ({ file := gzipRuns small, tree := 0x200001 }, .image .treeTooLong),
    -- Not an `Image`, one without a size, and one that is not aligned.
    ({ file := small.set 56 0 }, .image .notAnImage),
    ({ file := gzipRuns (small.set 56 0) }, .image .notAnImage),
    -- A gzip member inside another is not unpacked twice.
    ({ file := gzipRuns (LeanGz.gzipStored small) }, .image .notAnImage),
    ({ file := gzipRuns (image 700 (size := 0)) }, .image .noSize),
    ({ file := gzipRuns (image 700 (offset := 2)) }, .image .misaligned) ]

#guard accepted.all fun (c, kernel) => c.gives kernel
#guard refused.all fun (c, why) => c.refused why

/-- A short member with a bit of each byte changed, and cut at each length. -/
def damaged : List Case :=
  let member := gzipRuns (image 330 (zeros := 262))
  let changed := (List.range member.length).map fun i =>
    member.set i (member.getD i 0 ^^^ UInt8.ofNat (2 ^ (i * 5 % 8)))
  (changed ++ (List.range member.length).map member.take).map ({ file := · })

/-! ## Printing -/

/-- The refusal's code: gzip's own from 10 on, and placement's from 30 on. -/
def codeOf : Refusal → Nat
  | .wrongHash => 1
  | .trailingBytes => 2
  | .tooShort => 3
  | .moved => 4
  | .gzip why => 10 + why.ctorIdx
  | .image why => 30 + why.ctorIdx

/-- Bytes as their length, a count of words and those words. -/
def inWords (bytes : List UInt8) : List Nat :=
  let count := (bytes.length + 7) / 8
  bytes.length :: count ::
    (List.range count).map fun i => LeanGz.littleEndian ((bytes.drop (8 * i)).take 8)

/-- The case's line. -/
def Case.line (c : Case) : List Nat :=
  let start := match early c.ram c.file c.initramfs.toNat c.tree.toNat with
    | .ok l => if HasHash c.file c.hash then l.kernel else c.size.toNat
    | .error _ => c.size.toNat
  let at_ := fun offset => c.base.toNat + offset
  [c.base.toNat, c.size.toNat] ++ c.hash.map UInt64.toNat ++ inWords c.file ++
    [c.initramfs.toNat, c.tree.toNat, start] ++
    match c.answer with
    | .ok l => [1, at_ l.layout.kernel, at_ l.layout.initramfs, at_ l.layout.tree] ++
        inWords l.kernel
    | .error e => [0, codeOf e]

end WholeKernelLoadVectors

open WholeKernelLoadVectors in
/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for c in accepted.map (·.1) ++ refused.map (·.1) ++ damaged do
    IO.println (" ".intercalate (c.line.map toString))
