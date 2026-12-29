-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# A disk that several machines share: the core

The code that runs.  `rust/odo-core-extent` calls `place` for one extent after another, as
`Odo.Refinement.Extent.search` does, which is `Odo.Spec.Extent.locate`.  It keeps which sectors a
machine changed in words of memory, a bit each, and asks `marked` and `mark` about them.
-/

namespace Odo.Core.Extent

/-- Where in the real disk sector `sector` is, counted from the start of this extent, to be written
or read.  `access` and `changes` are the manifest's, and `marked` says that the machine changed the
sector.  2^62 if it is to be written and is only read.  If it is in a later extent: 2^63 and its
number there. -/
@[export odo_core_extent_place]
def place (sector first count access changes write marked : UInt64) : UInt64 :=
  if sector < count then
    if access == 2 && (write != 0 || marked != 0) then changes + sector
    else if access != 0 && write != 0 then 0x4000000000000000 else first + sector
  else 0x8000000000000000 + (sector - count)

/-- Whether the word that has the bit of a sector says that it was changed: 1 or 0. -/
@[export odo_core_extent_marked]
def marked (word sector : UInt64) : UInt64 := (word >>> (sector &&& 63)) &&& 1

/-- The word once the sector was changed. -/
@[export odo_core_extent_mark]
def mark (word sector : UInt64) : UInt64 := word ||| (1 <<< (sector &&& 63))

end Odo.Core.Extent
