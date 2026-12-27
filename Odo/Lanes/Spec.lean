-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Registers made of equal fields

A register that holds one field for each of several things: `lane` reads one
field and `pack` builds the register from all of them.
-/

namespace Odo.Spec.Lanes

/-- Field `i` of `v`, where fields are `bits` wide. -/
def lane (bits v i : Nat) : Nat := v / 2 ^ (bits * i) % 2 ^ bits

/-- Packs `count` fields of `bits` bits, the first lowest. -/
def pack (bits : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | count + 1, f => f 0 % 2 ^ bits + 2 ^ bits * pack bits count fun i => f (i + 1)

end Odo.Spec.Lanes
