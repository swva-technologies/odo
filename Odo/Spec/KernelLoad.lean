-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import LeanGz.Spec.Gzip
import Odo.Spec.KernelImage
import Odo.Spec.Sha256

/-!
# How a guest kernel is loaded: specification

A kernel's file is an arm64 `Image`, or a gzip member that unpacks to one.  An arm64
kernel cannot unpack itself, so its loader does.  `load` says what a file, the hash
that the manifest holds for it and the guest's RAM give: the kernel's bytes and where
each image goes, or the first reason to refuse them.

1. The hash of the file, as it is stored, must be the manifest's.
2. A file that starts with gzip's two magic bytes is a gzip member.
3. `peek` gives the kernel's first 64 bytes, which say how far into RAM it goes.
4. The images are placed as if the kernel had no more than those bytes.
5. `unpack` gives the kernel, in the room from its address to the end of the region.
   A gzip member must end where the file does.
6. The images are placed again, for the kernel's own header and its exact length.  The
   address must be the one it was unpacked to.

So what `peek` says decides where to unpack, and the layout does not rest on it.
`peek_agrees` says that it always tells the truth about a file that unpacks.

`LeanGz.gunzip` is Lean-gz's specification of gzip (decision D23).
-/

namespace Odo.Spec.KernelLoad

open Odo.Spec.GuestMem (Region)
open Odo.Spec.KernelImage (Header Layout place)

/-- Why a guest's kernel is not loaded. -/
inductive Refusal where
  /-- The file does not have the manifest's hash, or is too long to have one. -/
  | wrongHash
  /-- The file is a gzip member that cannot be unpacked into the room there is. -/
  | gzip (why : LeanGz.Refusal)
  /-- The gzip member ends before the file does. -/
  | trailingBytes
  /-- The kernel is shorter than its header. -/
  | tooShort
  /-- The images cannot be placed. -/
  | image (why : KernelImage.Refusal)
  /-- The kernel's address is not the one it was unpacked to. -/
  | moved
  deriving DecidableEq, Repr

/-- The length of a kernel's header. -/
def headerBytes : Nat := 64

/-- Little-endian word `i` of a kernel. -/
def wordAt (bytes : List UInt8) (i : Nat) : UInt64 :=
  .ofNat (LeanGz.littleEndian ((bytes.drop (8 * i)).take 8))

/-- What a kernel's header says. -/
def headerOf (bytes : List UInt8) : Header :=
  .ofWords (wordAt bytes 1) (wordAt bytes 2) (wordAt bytes 7)

/-- The file starts with gzip's magic bytes. -/
def isGzip (file : List UInt8) : Bool := file.take 2 == [0x1f, 0x8b]

/-- The file has this hash, as the manifest holds it. -/
def HasHash (file : List UInt8) (hash : List UInt64) : Prop :=
  file.length < 2 ^ 61 ∧ (List.range 4).map (Sha256.digest file).manifestWord = hash

instance (file : List UInt8) (hash : List UInt64) : Decidable (HasHash file hash) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The room in which the first bytes are unpacked.  Gzip writes a match or a stored
block whole or not at all, and the longest is a stored block of 65,535 bytes.  One that
starts before byte 64 fits. -/
def peekRoom : Nat := 65600

/-- The kernel's first 64 bytes. -/
def peek (file : List UInt8) : Except Refusal (List UInt8) :=
  if isGzip file then
    let r := LeanGz.gunzip peekRoom file
    if headerBytes < r.bytes.size then .ok (r.bytes.toList.take headerBytes)
    else match r.ending with
      | .error why => .error (.gzip why)
      | .ok _ => if r.bytes.size = headerBytes then .ok r.bytes.toList else .error .tooShort
  else if file.length < headerBytes then .error .tooShort
  else .ok (file.take headerBytes)

/-- The kernel's bytes, if there are at most `room` of them. -/
def unpack (room : Nat) (file : List UInt8) : Except Refusal (List UInt8) :=
  if isGzip file then
    let r := LeanGz.gunzip room file
    match r.ending with
    | .error why => .error (.gzip why)
    | .ok used => if used = file.length then .ok r.bytes.toList else .error .trailingBytes
  else if room < file.length then .error (.image .doesNotFit)
  else .ok file

/-- Places the images for a kernel of `length` bytes that starts with `first`. -/
def placeFor (ram : Region) (first : List UInt8) (length initramfs tree : Nat) :
    Except Refusal Layout :=
  match place ram (headerOf first) length initramfs tree with
  | .ok l => .ok l
  | .error why => .error (.image why)

/-- The layout that says where to unpack. -/
def early (ram : Region) (file : List UInt8) (initramfs tree : Nat) : Except Refusal Layout :=
  match peek file with
  | .error e => .error e
  | .ok first => placeFor ram first headerBytes initramfs tree

/-- A kernel that was accepted. -/
structure Loaded where
  /-- Where each image goes. -/
  layout : Layout
  /-- The kernel's bytes. -/
  kernel : List UInt8
  deriving DecidableEq, Repr

/-- Accepts the kernel that was unpacked to the offset `at_`. -/
def settle (ram : Region) (at_ : Nat) (kernel : List UInt8) (initramfs tree : Nat) :
    Except Refusal Loaded :=
  if kernel.length < headerBytes then .error .tooShort
  else match placeFor ram kernel kernel.length initramfs tree with
    | .error e => .error e
    | .ok l => if l.kernel = at_ then .ok ⟨l, kernel⟩ else .error .moved

/-- Loads a guest's kernel, with an initial file system and a device tree of these
lengths beside it. -/
def load (ram : Region) (hash : List UInt64) (file : List UInt8) (initramfs tree : Nat) :
    Except Refusal Loaded :=
  if ¬ HasHash file hash then .error .wrongHash
  else match early ram file initramfs tree with
    | .error e => .error e
    | .ok l => match unpack (ram.size.toNat - l.kernel) file with
      | .error e => .error e
      | .ok kernel => settle ram l.kernel kernel initramfs tree

/-- What an accepted kernel is: the decoding of a whole gzip member, or the file. -/
def IsKernelOf (kernel file : List UInt8) (room : Nat) : Prop :=
  if isGzip file then LeanGz.gunzip room file = ⟨kernel.toArray, .ok file.length⟩
  else kernel = file

theorem unpack_ok {room : Nat} {file kernel : List UInt8} (h : unpack room file = .ok kernel) :
    IsKernelOf kernel file room := by
  unfold unpack at h
  unfold IsKernelOf
  split at h
  · next hz =>
    simp only [hz, ite_true]
    generalize LeanGz.gunzip room file = r at h ⊢
    obtain ⟨bytes, ending⟩ := r
    dsimp only at h
    cases ending with
    | error why => cases h
    | ok used =>
      dsimp only at h
      split at h
      · next hu => cases h; subst hu; rfl
      · cases h
  · next hz =>
    split at h
    · cases h
    · cases h; rw [ite_eq_right hz]

/-- **What `load` accepts.**  The file has the manifest's hash.  The kernel is what the
file holds.  It is unpacked to the address the layout gives it, and the layout is what
Linux's boot protocol asks for a kernel with that header and that length. -/
theorem load_sound {ram : Region} (hbase : ram.base.toNat % 4096 = 0) {hash : List UInt64}
    {file : List UInt8} {initramfs tree : Nat} {l : Loaded}
    (h : load ram hash file initramfs tree = .ok l) :
    HasHash file hash ∧ IsKernelOf l.kernel file (ram.size.toNat - l.layout.kernel) ∧
      l.layout.Good ram (headerOf l.kernel) l.kernel.length initramfs tree := by
  unfold load at h
  split at h
  · cases h
  next hh =>
  split at h
  · cases h
  split at h
  · cases h
  next e _ kernel hu =>
  unfold settle placeFor at h
  split at h
  · cases h
  split at h
  · cases h
  next p hp =>
  split at hp <;> cases hp
  next hp =>
  split at h
  · next he =>
    cases h
    exact ⟨Decidable.not_not.mp hh, he ▸ unpack_ok hu, KernelImage.place_good hbase hp⟩
  · cases h

end Odo.Spec.KernelLoad
