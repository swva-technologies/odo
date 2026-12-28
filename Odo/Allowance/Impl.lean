-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# An allowance: the core

The code that runs.  `Odo.Refinement.Allowance` proves that it answers as
`Odo.Spec.Allowance` does.
-/

namespace Odo.Core.Allowance

/-- How many ticks the allowance is behind. -/
@[inline] def behind (now whole : UInt64) : UInt64 := if now ≤ whole then whole - now else 0

/-- How many of the units that a guest wants it is given. -/
@[export odo_core_allowance_grant]
def grant (now whole wanted cost burst : UInt64) : UInt64 :=
  let owed := behind now whole
  let left := if owed ≤ burst then (burst - owed) / cost else 0
  if wanted ≤ left then wanted else left

/-- When the allowance is whole again after so many units were given. -/
@[export odo_core_allowance_after]
def after (now whole granted cost : UInt64) : UInt64 :=
  (if now ≤ whole then whole else now) + granted * cost

/-- How many ticks until there is a unit. -/
@[export odo_core_allowance_delay]
def delay (now whole cost burst : UInt64) : UInt64 :=
  let next := behind now whole + cost
  if next ≤ burst then 0 else next - burst

end Odo.Core.Allowance
