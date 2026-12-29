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
`Odo.Refinement.Extent.search` does, which is `Odo.Spec.Extent.locate`.
-/

namespace Odo.Core.Extent

/-- Where in the real disk sector `sector` is, counted from the start of this extent.  2^62 if it
is to be written and `access` says that this extent is only read.  If it is in a later one: 2^63
and its number there. -/
@[export odo_core_extent_place]
def place (sector first count access write : UInt64) : UInt64 :=
  if sector < count then
    if access != 0 && write != 0 then 0x4000000000000000 else first + sector
  else 0x8000000000000000 + (sector - count)

end Odo.Core.Extent
