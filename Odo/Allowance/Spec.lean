-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# An allowance: specification

Some things that a service hands out are scarce, and shared by guests that must not be able to
take them from each other: random bytes, which the hardware makes slowly.  So each guest has
an allowance of its own.  It grows by one unit every `cost` ticks, up to what `burst` ticks
make, and what a guest is given is taken off.

The allowance is kept as one number, the count at which it is `whole` again.  A guest that
has taken nothing for long has one that lies in the past.  Each unit that it takes moves it
`cost` ticks on, and it may never lie more than `burst` ticks ahead.
-/

namespace Odo.Spec.Allowance

/-- How fast an allowance grows. -/
structure Rate where
  /-- How many ticks make one unit. -/
  cost : Nat
  /-- How many ticks it grows for at most. -/
  burst : Nat
  deriving DecidableEq, Repr

/-- What a rate must be: a unit costs something, and one can be saved up. -/
def Rate.Valid (r : Rate) : Prop := 0 < r.cost ∧ r.cost ≤ r.burst

/-- How many units there are at a count. -/
def Rate.left (r : Rate) (now whole : Nat) : Nat := (now + r.burst - max now whole) / r.cost

/-- How many of the units that a guest wants it is given. -/
def Rate.grant (r : Rate) (now whole wanted : Nat) : Nat := min wanted (r.left now whole)

/-- When the allowance is whole again after so many units were given. -/
def Rate.after (r : Rate) (now whole granted : Nat) : Nat := max now whole + granted * r.cost

/-- How many ticks until there is a unit. -/
def Rate.delay (r : Rate) (now whole : Nat) : Nat := max now whole + r.cost - (now + r.burst)

/-! ## A guest at work -/

/-- What a guest is given in all when it wants so much at each of these counts, and when its
allowance is whole in the end. -/
def Rate.run (r : Rate) (whole : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, whole)
  | (now, wanted) :: rest =>
    let granted := r.grant now whole wanted
    let (more, last) := r.run (r.after now whole granted) rest
    (granted + more, last)

end Odo.Spec.Allowance
