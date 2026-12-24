-- SPDX-License-Identifier: GPL-3.0-or-later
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

/-- A packed field reads back. -/
theorem lane_pack (bits : Nat) : ∀ (count i : Nat) (f : Nat → Nat), i < count →
    lane bits (pack bits count f) i = f i % 2 ^ bits
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | count + 1, 0, f, _ => by
    simp [lane, pack, Nat.add_mul_mod_self_left]
  | count + 1, i + 1, f, h => by
    have ih := lane_pack bits count i (fun i => f (i + 1)) (Nat.lt_of_succ_lt_succ h)
    simp only [lane, pack] at ih ⊢
    rw [Nat.mul_succ, Nat.add_comm (bits * i) bits, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos bits),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos bits)), Nat.zero_add]
    exact ih

/-- A register field is below its width's limit. -/
theorem lane_lt (bits v i : Nat) : lane bits v i < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos bits)

end Odo.Spec.Lanes
