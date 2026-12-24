-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Program files: the core

The code that runs.  It is two functions on machine words, so it reads no
memory and needs no allocator: the caller reads each word from the file and
passes it in.  `Odo.Refinement.Elf` proves that they give the specification's
answers.  Both answer 0 to refuse.
-/

namespace Odo.Core.Elf

/-- The number of segments of a file whose header holds these words
(`Odo.Spec.Elf.Header`, in the same order) and which has `length` bytes. -/
@[export odo_core_elf_segments]
def segments (identity padding machine table sizes counts length : UInt64) : UInt64 :=
  let count := counts &&& 0xffff
  if (identity == 0x00010102464c457f || identity == 0x03010102464c457f) && padding == 0 &&
      machine == 0x0000000100b70002 &&
      table == 64 && sizes == 0x0038004000000000 &&
      decide (0 < count) && decide (count ≤ 16) && decide (64 + 56 * count ≤ length) then count
  else 0

/-- Accepts one segment, whose program header holds these words
(`Odo.Spec.Elf.ProgramHeader`, in the same order).  `lowest` is the first
address no earlier segment took; the answer is the one for the next. -/
@[export odo_core_elf_accept]
def accept (lowest length kind offset address fileBytes bytes : UInt64) : UInt64 :=
  if (kind == 0x400000001 || kind == 0x500000001 || kind == 0x600000001) &&
      address &&& 0xfff == 0 && decide (lowest ≤ address) && decide (0 < bytes) &&
      decide (address ≤ 0x800000000000) && decide (bytes ≤ 0x800000000000 - address) &&
      decide (fileBytes ≤ bytes) && decide (fileBytes ≤ length) &&
      decide (offset ≤ length - fileBytes) then
    ((address + bytes + 0xfff) >>> 12) <<< 12
  else 0

end Odo.Core.Elf
