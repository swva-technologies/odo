-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Lanes.Spec

/-!
# Registers made of equal fields: lemmas for refinements
-/

namespace Odo.Spec.Lanes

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
