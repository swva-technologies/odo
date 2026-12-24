-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The boot bundle: the core

The code that runs, as two functions on machine words.  The caller reads the
words of the header and of each line of the table and passes them in.
`Odo.Refinement.Bundle` proves that they give the specification's answers.
Both answer 0 to refuse.
-/

namespace Odo.Core.Bundle

/-- The number of items of a bundle whose header holds these words, when the
caller has `length` bytes. -/
@[export odo_core_bundle_items]
def items (magic count total reserved length : UInt64) : UInt64 :=
  if magic == 0x314c444e424f444f && reserved == 0 && decide (0 < count) &&
      decide (count ≤ 256) && decide (32 + 32 * count ≤ total) && decide (total ≤ length) then
    count
  else 0

/-- Accepts one line of the table.  `lowest` is one past the last byte already
taken; the answer is one past the item's. -/
@[export odo_core_bundle_accept]
def accept (lowest total kind offset length reserved : UInt64) : UInt64 :=
  if (kind == 1 || kind == 2 || kind == 3) && reserved == 0 && offset &&& 0xfff == 0 &&
      decide (lowest ≤ offset) && decide (0 < length) && decide (length ≤ total) &&
      decide (offset ≤ total - length) then
    offset + length
  else 0

end Odo.Core.Bundle
