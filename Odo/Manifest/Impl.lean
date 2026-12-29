-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The manifest: the validator that runs

Each function checks one row and is linked into `rust/odo-core-manifest`, which
reads the rows and runs the loops of `Odo.Refinement.Manifest.validate`.
`Odo.Spec.Manifest` says what a manifest is and why one is refused.

An answer below 2^63 is what the row leaves to the next one: the lowest number
that row may use, or the budgets given out so far, 16 bits for each core.  Any other is a refusal, 2^63
and the refusal's code.
-/

namespace Odo.Core.Manifest

/-- A refusal, by its code. -/
@[inline] def refuse (code : UInt64) : UInt64 := 0x8000000000000000 + code

/-- `rest`, if the condition holds. -/
@[inline] def need (c : Bool) (code rest : UInt64) : UInt64 := if c then rest else refuse code

/-- The words of a row of each table. -/
@[inline] def width (table : UInt64) : UInt64 :=
  if table == 0 then 2 else if table == 1 then 5 else if table == 2 then 6
  else if table == 3 then 6 else if table == 4 then 5 else if table == 5 then 5
  else if table == 9 then 2 else if table == 10 then 9 else if table == 11 then 2
  else if table == 12 then 7 else 3

/-- The most rows of each table. -/
@[inline] def limit (table : UInt64) : UInt64 :=
  if table == 0 then 32 else if table == 1 then 64 else if table == 2 then 64
  else if table == 3 then 32 else if table == 4 then 128
  else if table == 9 then 1 else if table == 10 then 32 else if table == 11 then 8
  else if table == 12 then 128 else 256

/-- The word the first table starts at. -/
@[export odo_core_manifest_begin] def begin (magic length : UInt64) : UInt64 :=
  need (magic == 0x3754464e4d4f444f && decide (14 ≤ length)) 1 14

/-- The word after table `table`, which has `count` rows and starts at word
`start` of `length`.  The last table must end the manifest. -/
@[export odo_core_manifest_table] def table (table start count length : UInt64) : UInt64 :=
  need (decide (table < 13) && decide (count ≤ limit table) && decide (length < 0x100000000) &&
      decide (start ≤ length) && decide (width table * count ≤ length - start) &&
      (table != 12 || width table * count == length - start)) 1
    (start + width table * count)

/-- Whether information may flow from one label to another. -/
@[inline] def flowsTo (a b : UInt64) : Bool := a &&& b == a

/-- One domain. -/
@[export odo_core_manifest_domain] def domain (domains label reach : UInt64) : UInt64 :=
  need (decide (label < 4)) 2 <| need (reach >>> domains == 0) 6 0

/-- One domain against another. -/
@[export odo_core_manifest_flow] def flow (label reach other otherLabel : UInt64) : UInt64 :=
  let declared := (reach >>> other) &&& 1 == 1
  let permitted := flowsTo label otherLabel
  need (!declared || permitted) 3 <| need (!permitted || declared) 4 0

/-- One image. -/
@[export odo_core_manifest_image] def image (lowest item : UInt64) : UInt64 :=
  need (decide (item < 256) && decide (lowest ≤ item)) 5 (item + 1)

/-- What something is given to run with. -/
@[inline] def run (used core priority budget period : UInt64) : UInt64 :=
  let share := (budget * 1000 + period - 1) / period
  let shift := core * 16
  let before := (used >>> shift) &&& 0xffff
  need (decide (core < 4) && decide (priority < 256)) 11 <|
  need (decide (0 < budget) && decide (budget ≤ period) &&
    decide (period ≤ 0x40000000000000)) 12 <|
  need (decide (before ≤ 1000) && decide (share ≤ 1000 - before)) 13 (used + share <<< shift)

/-- One program. -/
@[export odo_core_manifest_program] def program
    (used domains images domain image core priority budget period : UInt64) : UInt64 :=
  need (decide (domain < domains)) 6 <| need (decide (image < images)) 7 <|
  run used core priority budget period

/-- One machine. -/
@[export odo_core_manifest_machine] def machine
    (lowest programs images monitor image initramfs commandLine flags address : UInt64) :
    UInt64 :=
  need (decide (monitor < programs)) 8 <| need (decide (lowest ≤ monitor)) 14 <|
  need (decide (image < images) && decide (initramfs ≤ images) &&
    decide (commandLine ≤ images)) 7 <|
  need (decide (flags < 2048)) 15 <|
  need (decide (address < 0x1000000000000) && address &&& 1 == 0) 34 (monitor + 1)

/-- One virtual CPU. -/
@[export odo_core_manifest_vcpu] def vcpu
    (used machines machine core priority budget period : UInt64) : UInt64 :=
  need (decide (machine < machines)) 9 <| run used core priority budget period

/-- An owner, then the rest of its row. -/
@[inline] def owned (programs machines guest owner rest : UInt64) : UInt64 :=
  need (decide (guest < 2)) 15 <| need (guest != 0 || decide (owner < programs)) 8 <|
  need (guest != 1 || decide (owner < machines)) 9 rest

/-- One region. -/
@[export odo_core_manifest_region] def region
    (lowest programs machines base length use guest owner : UInt64) : UInt64 :=
  need (decide (use < 4)) 15 <| owned programs machines guest owner <|
  need (base &&& 0xfff == 0 && length &&& 0xfff == 0 && decide (0 < length) &&
    decide (length ≤ 0x10000000000) && decide (base ≤ 0x10000000000 - length)) 16 <|
  need (decide (lowest ≤ base)) 17 <| need (use != 3 || guest == 0) 18 (base + length)

/-- One share, of a region with this use and owner.  `flags` are the machine's
that owns the region, if one does. -/
@[export odo_core_manifest_share] def share
    (lowest programs regions region program write use guest flags ownerLabel label : UInt64) :
    UInt64 :=
  let key := region * 256 + program
  need (decide (program < programs)) 8 <| need (decide (write < 2)) 15 <|
  need (decide (region < regions)) 10 <| need (decide (lowest ≤ key)) 19 <|
  need (use == 1 || (use == 0 && guest == 1 && flags &&& 2 == 2)) 20 <|
  need (flowsTo ownerLabel label && (write != 1 || flowsTo label ownerLabel)) 21 (key + 1)

/-- One interrupt. -/
@[export odo_core_manifest_interrupt] def interrupt
    (lowest programs machines number guest owner : UInt64) : UInt64 :=
  need (decide (32 ≤ number) && decide (number < 512)) 22 <|
  need (decide (lowest ≤ number)) 23 <| owned programs machines guest owner (number + 1)

/-- One channel, between programs with these labels. -/
@[export odo_core_manifest_channel] def channel
    (lowest programs source target signal sourceLabel targetLabel : UInt64) : UInt64 :=
  let key := (source * 256 + target) * 2 + signal
  need (decide (source < programs) && decide (target < programs)) 8 <|
  need (decide (signal < 2)) 15 <| need (source != target) 24 <|
  need (decide (lowest ≤ key)) 19 <|
  need (if signal == 1 then flowsTo sourceLabel targetLabel else sourceLabel == targetLabel) 25
    (key + 1)

/-- The desktop. -/
@[export odo_core_manifest_desktop] def desktop (programs screen input : UInt64) : UInt64 :=
  need (decide (screen < programs) && decide (input < programs)) 8 <|
  need (screen != input) 26 0

/-- A letter, a digit or a hyphen. -/
@[inline] def readable (c : UInt64) : Bool :=
  (decide (48 ≤ c) && decide (c ≤ 57)) || (decide (65 ≤ c) && decide (c ≤ 90)) ||
    (decide (97 ≤ c) && decide (c ≤ 122)) || c == 45

/-- The character at bit `shift` of half a name is readable, or the name has ended:
this half is zero from there on, and so is the half `after` it. -/
@[inline] def character (half after shift : UInt64) : Bool :=
  readable ((half >>> shift) &&& 0xff) || (half >>> shift == 0 && after == 0)

/-- Every character of half a name. -/
@[inline] def characters (half after : UInt64) : Bool :=
  character half after 0 && character half after 8 && character half after 16 &&
    character half after 24 && character half after 32 && character half after 40 &&
    character half after 48 && character half after 56

/-- One window, of a machine with this label. -/
@[export odo_core_manifest_window] def window
    (lowest machines desktops machine name0 name1 color hears label screenLabel
      inputLabel : UInt64) : UInt64 :=
  need (decide (machine < machines)) 9 <| need (decide (lowest ≤ machine)) 19 <|
  need (desktops != 0) 27 <|
  need (name0 != 0 && characters name0 name1 && characters name1 0) 28 <|
  need (decide (color < 0x1000000) && decide (hears < 2)) 15 <|
  need (flowsTo label screenLabel && (hears != 1 || flowsTo inputLabel label)) 29 (machine + 1)

/-- The pictures of one window, in a region with this use, owner and length.
`domain` is the domain of the region's owner, and `home` the machine's. -/
@[export odo_core_manifest_pictures] def pictures
    (regions region width height slots use guest length domain home : UInt64) : UInt64 :=
  need (decide (region < regions)) 10 <|
  need (use == 1 && guest == 0 && domain == home) 30 <|
  need (decide (0 < width) && decide (width ≤ 4096) && decide (0 < height) &&
    decide (height ≤ 4096) && decide (0 < slots) && decide (slots ≤ 16)) 31 <|
  need (decide (((width * height * 4 + 0xfff) >>> 12 <<< 12) * slots ≤ length)) 32 0

/-- One window against another. -/
@[export odo_core_manifest_alike] def alike
    (name0 name1 color region otherName0 otherName1 otherColor otherRegion : UInt64) : UInt64 :=
  need (!((name0 == otherName0 && name1 == otherName1 && color == otherColor) ||
    region == otherRegion)) 33 0

/-- One machine's network address against another's. -/
@[export odo_core_manifest_apart] def apart (address other : UInt64) : UInt64 :=
  need (address == 0 || address != other) 35 0

/-- One virtual CPU, of machine `owner`, when those of `machine` are counted. -/
@[export odo_core_manifest_tally] def tally (count machine owner : UInt64) : UInt64 :=
  if owner == machine then need (decide (count < 4)) 36 (count + 1) else count

/-- So many virtual CPUs are some. -/
@[export odo_core_manifest_processors] def processors (count : UInt64) : UInt64 :=
  need (decide (0 < count)) 36 0

/-- Whether the devices of a machine with these flags have one pool in common. -/
@[inline] def common (flags : UInt64) : Bool := flags &&& 32 == 32

/-- Whether a machine with these flags has a disk for its firmware's variables. -/
@[inline] def variables (flags : UInt64) : Bool := flags &&& 1024 == 1024

/-- Where its devices' common pool begins. -/
@[inline] def commonPlace (flags : UInt64) : UInt64 := if variables flags then 0x200000 else 0

/-- Whether a machine with these flags and this address has a virtio device beside those of its
window, for its kernel. -/
@[inline] def served (flags address : UInt64) : Bool :=
  flags &&& 16 == 16 || address != 0 || flags &&& 64 == 64 || flags &&& 128 == 128 ||
    flags &&& 256 == 256

/-- Nothing that is there begins at `place` in the `length` bytes from `offset` on. -/
@[inline] def without (there : Bool) (place offset length : UInt64) : Bool :=
  !there || decide (place < offset) || decide (offset + length ≤ place)

/-- One region, when the RAM of `machine` is put together, of which there are `offset` bytes
already.  `flags` and `address` are the machine's, and `pictures` is the length of the region
for its window's pictures. -/
@[export odo_core_manifest_piece] def piece
    (offset machine flags address pictures length use guest owner : UInt64) : UInt64 :=
  if guest == 1 && owner == machine && decide (use < 2) then
    need (decide (length ≤ 0x7fc0000000) && decide (offset ≤ 0x7fc0000000 - length)) 39 <|
    need (use != 1 ||
      (offset == (if common flags then 0 else 0x1000000) && variables flags &&
        length == 0x200000) ||
      if common flags then offset == commonPlace flags && served flags address && pictures == 0 &&
        decide (length ≤ 0x40000000)
      else (offset == 0 && flags &&& 16 == 16 && length == 0x800000) ||
        (offset == 0x800000 && address != 0 && length == 0x200000) ||
        (offset == 0xa00000 && flags &&& 64 == 64 && length == 0x200000) ||
        (offset == 0xc00000 && flags &&& 128 == 128 && length == 0x200000) ||
        (offset == 0xe00000 && flags &&& 256 == 256 && length == 0x200000) ||
        (offset == 0x1200000 && pictures != 0 && decide (pictures ≤ length) &&
          length &&& 0x1fffff == 0 && decide (length ≤ 0x40000000))) 37 <|
    need (use != 0 ||
      if common flags then decide (commonPlace flags < offset)
      else (flags &&& 16 != 16 || decide (0 < offset)) &&
        without (address != 0) 0x800000 offset length &&
        without (flags &&& 64 == 64) 0xa00000 offset length &&
        without (flags &&& 128 == 128) 0xc00000 offset length &&
        without (flags &&& 256 == 256) 0xe00000 offset length &&
        without (variables flags) 0x1000000 offset length &&
        without (pictures != 0) 0x1200000 offset length) 38
      (offset + length)
  else offset

/-- So many bytes are enough RAM for the machine. -/
@[export odo_core_manifest_enough] def enough (size flags address pictures : UInt64) : UInt64 :=
  need (decide (0 < size) && (if common flags then decide (commonPlace flags < size)
    else (!served flags address && pictures == 0 && !variables flags) ||
      decide (0x1200000 < size))) 39 0

/-- One disk. -/
@[export odo_core_manifest_disk] def disk (programs server sectors : UInt64) : UInt64 :=
  need (decide (server < programs)) 8 <|
  need (decide (0 < sectors) && decide (sectors ≤ 0x40000000000000)) 41 0

/-- The first sector that is written for an extent. -/
@[inline] def writtenFrom (first access changes : UInt64) : UInt64 :=
  if access == 0 then first else if access == 2 then changes else 0

/-- One past the last. -/
@[inline] def writtenTo (first count access changes : UInt64) : UInt64 :=
  if access == 0 then first + count else if access == 2 then changes + count else 0

/-- Whether two ranges have no sector in common. -/
@[inline] def disjoint (a aEnd b bEnd : UInt64) : Bool := decide (aEnd ≤ b) || decide (bEnd ≤ a)

/-- One extent, for the use `use` and of a disk with so many sectors and a server with this label, for
a machine with label `label`.  What `access` and `changes` mean, `Odo.Spec.Manifest.Extent` says. -/
@[export odo_core_manifest_extent] def extent
    (machines disks machine disk first count use access changes sectors serverLabel label :
      UInt64) : UInt64 :=
  need (decide (machine < machines)) 9 <| need (decide (use < 2)) 15 <|
  need (use != 1 || decide (2048 ≤ count)) 47 <| need (decide (disk < disks)) 40 <|
  need (decide (access ≤ 2) && (access == 2 || changes == 0)) 15 <|
  need (decide (0 < count) && decide (count ≤ sectors) && decide (first ≤ sectors - count) &&
    decide (changes ≤ sectors - count)) 42 <|
  need (access != 2 || disjoint changes (changes + count) first (first + count)) 45 <|
  need (flowsTo label serverLabel && flowsTo serverLabel label) 43 0

/-- One extent against another. -/
@[export odo_core_manifest_separate] def separate
    (machine disk first count use access changes otherMachine otherDisk otherFirst otherCount
      otherUse otherAccess otherChanges : UInt64) : UInt64 :=
  need (machine != otherMachine || use != otherUse || disk == otherDisk) 44 <|
  let from' := writtenFrom first access changes
  let to := writtenTo first count access changes
  let otherFrom := writtenFrom otherFirst otherAccess otherChanges
  let otherTo := writtenTo otherFirst otherCount otherAccess otherChanges
  need (disk != otherDisk || (disjoint from' to otherFirst (otherFirst + otherCount) &&
    disjoint from' to otherFrom otherTo &&
    disjoint otherFrom otherTo first (first + count))) 45 0

/-- A machine with these flags has so many extents for its disk, and so many for the one of its
firmware's variables. -/
@[export odo_core_manifest_stored] def stored (flags extents kept : UInt64) : UInt64 :=
  need ((flags &&& 16 == 16) == decide (0 < extents)) 46 <|
  need (variables flags == decide (0 < kept)) 46 0

end Odo.Core.Manifest
