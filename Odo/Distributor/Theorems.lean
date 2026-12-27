-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Spec
import Odo.Lanes.Refinement

/-!
# The interrupt distributor: theorems
-/

namespace Odo.Spec.Distributor

open Odo.Spec.Decode (Width)
open Odo.Spec.Lanes

/-! ## What holds -/

/-- `modify`, seen through `get`. -/
theorem get_modify (s : Distributor) (cpu first count : Nat) (f : Nat → Irq → Irq) (c n : Nat) :
    (s.modify cpu first count f).get c n =
      if first ≤ n ∧ n < first + count ∧ n < s.lines ∧ bank c n = bank cpu n then
        f (n - first) (s.get c n)
      else s.get c n := rfl

/-- A reserved access reads zero. -/
theorem read_reserved {offset : Nat} {width : Width} (h : Register.ofAccess? offset width = none)
    (s : Distributor) (cpu : Nat) : s.read cpu offset width = 0 := by
  simp only [Distributor.read, h]

/-- A reserved access writes nothing. -/
theorem write_reserved {offset : Nat} {width : Width} (h : Register.ofAccess? offset width = none)
    (s : Distributor) (cpu value : Nat) : s.write cpu offset width value = s := by
  simp only [Distributor.write, h]

/-- An interrupt the distributor does not have cannot be changed by a write to
a per-interrupt register. -/
theorem writeRegister_absent (s : Distributor) (cpu value : Nat) (r : Register) (c n : Nat)
    (hr : r ≠ .generate) (hn : s.lines ≤ n) :
    (s.writeRegister cpu value r).get c n = s.get c n := by
  cases r <;> first
    | rfl
    | exact absurd rfl hr
    | (simp only [Distributor.writeRegister, get_modify]
       rw [ite_eq_right (by omega)])

/-- One processor's writes do not change another's private interrupts, except
by sending it an SGI. -/
theorem writeRegister_private (s : Distributor) (cpu value : Nat) (r : Register) {c n : Nat}
    (hr : r ≠ .generate) (hc : c ≠ cpu) (hn : n < 32) :
    (s.writeRegister cpu value r).get c n = s.get c n := by
  have hb : bank c n ≠ bank cpu n := by simp only [bank, hn, ite_true]; exact hc
  cases r <;> first
    | rfl
    | exact absurd rfl hr
    | (simp only [Distributor.writeRegister, get_modify]
       rw [ite_eq_right fun h => hb h.2.2.2])

/-- Sending an SGI changes nothing but what its processors are to receive. -/
theorem send_frame (s : Distributor) (cpu n targets c m : Nat) :
    { (s.send cpu n targets).get c m with sent := (s.get c m).sent } = s.get c m := by
  simp only [Distributor.send, Distributor.get]
  split <;> rfl

/-- An SGI is not lost: it is pending from its sender once a processor that it names has
received it, whatever that processor acknowledged in between. -/
theorem send_received (s : Distributor) {cpu n targets c : Nat} (hn : n < 16)
    (ht : targets.testBit c = true) (hs : cpu < s.processors) (hl : n < s.lines) (n' source : Nat) :
    ((((s.send cpu n targets).acknowledged c n' source).received c).get c n).sources.testBit cpu =
      true := by
  have hb : bank c n = c := by simp only [bank]; rw [ite_eq_left (by omega)]
  have he : 2 ^ cpu &&& s.everyone = 2 ^ cpu := by
    rw [Distributor.everyone, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  have hg : (((s.send cpu n targets).acknowledged c n' source).get c n).sent =
      (s.get c n).sent ||| 2 ^ cpu := by
    have : ((s.send cpu n targets).get c n).sent = (s.get c n).sent ||| 2 ^ cpu := by
      simp only [Distributor.send, Distributor.get, hb, hn, ht, and_self, ite_true, he]
    rw [Distributor.acknowledged, get_modify]
    split <;> exact this
  rw [Distributor.received, get_modify, ite_eq_left ⟨Nat.zero_le _, by omega, hl, rfl⟩, hg]
  simp [Nat.testBit_or]

/-- Writing a set or clear enable register, seen by reading the enables back:
each bit written as 1 takes the register's value, and each written as 0 keeps
its own.  SGIs stay as they are. -/
theorem enable_readback (s : Distributor) (cpu value first k : Nat) (set set' : Bool)
    (hk : k < 32) (hl : first + k < s.lines) :
    lane 1 ((s.writeRegister cpu value (.enable set first)).readRegister cpu
        (.enable set' first)) k =
      if lane 1 value k = 1 ∧ ¬ isSgi (first + k) then set.toNat
      else (s.get cpu (first + k)).enabled.toNat := by
  have hm : ∀ b : Bool, b.toNat % 2 ^ 1 = b.toNat := by decide
  simp only [Distributor.readRegister, Distributor.readFields]
  rw [lane_pack 1 32 k _ hk]
  have hlines : (s.writeRegister cpu value (.enable set first)).lines = s.lines := rfl
  simp only [hlines, hl, ite_true, hm]
  simp only [Distributor.writeRegister, Register.span, get_modify]
  rw [ite_eq_left ⟨by omega, by omega, hl, trivial⟩]
  simp only [Nat.add_sub_cancel_left, Register.apply]
  split <;> rfl

/-- The mask of existing processors confines a value to them. -/
theorem and_everyone_lt (s : Distributor) (v : Nat) : v &&& s.everyone < 2 ^ s.processors :=
  Nat.and_lt_two_pow v (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

/-- After reset. -/
theorem reset_wellFormed (processors lines : Nat) :
    (Distributor.reset processors lines).WellFormed := fun _ _ =>
  ⟨rfl, Nat.zero_lt_succ _, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, id⟩

/-- A change that keeps each interrupt well formed keeps the distributor so. -/
theorem modify_wellFormed {s : Distributor} (wf : s.WellFormed) {cpu first count : Nat}
    {f : Nat → Irq → Irq}
    (hf : ∀ k i, i.WellFormed s.processors (first + k) →
      (f k i).WellFormed s.processors (first + k)) :
    (s.modify cpu first count f).WellFormed := by
  intro b n
  simp only [Distributor.modify]
  split
  · rename_i h
    have hn : first + (n - first) = n := by omega
    have := hf (n - first) (s.irq b n) (by rw [hn]; exact wf b n)
    rwa [hn] at this
  · exact wf b n

/-- What a register write does to one interrupt keeps it well formed. -/
theorem apply_wellFormed (s : Distributor) (r : Register) (n : Nat) {v : Nat} {i : Irq}
    (hv : v < 256) (wf : i.WellFormed s.processors n) :
    (r.apply s.everyone s.processors n v i).WellFormed s.processors n := by
  obtain ⟨hp, hr, ht, hs, hu, he⟩ := wf
  cases r <;> simp only [Register.apply]
  case priority => exact ⟨by simp only; omega, by simp only; omega, ht, hs, hu, he⟩
  case enable =>
    split
    · rename_i h; exact ⟨hp, hr, ht, hs, hu, fun h' => absurd h' h.2⟩
    · exact ⟨hp, hr, ht, hs, hu, he⟩
  case targets =>
    split
    · exact ⟨hp, hr, and_everyone_lt s v, hs, hu, he⟩
    · exact ⟨hp, hr, ht, hs, hu, he⟩
  case sgiPending set _ _ =>
    refine ⟨hp, hr, ht, ?_, hu, he⟩
    simp only
    split
    · exact Nat.or_lt_two_pow hs (and_everyone_lt s v)
    · exact Nat.xor_lt_two_pow hs (Nat.and_lt_two_pow _ (and_everyone_lt s v))
  all_goals first
    | exact ⟨hp, hr, ht, hs, hu, he⟩
    | (split <;> exact ⟨hp, hr, ht, hs, hu, he⟩)

/-- No write a guest makes, to any offset with any value, breaks the state. -/
theorem write_wellFormed {s : Distributor} (wf : s.WellFormed) (cpu offset : Nat) (width : Width)
    (value : Nat) : (s.write cpu offset width value).WellFormed := by
  have narrow : ∀ bits, bits ≤ 8 → ∀ k, lane bits value k < 256 := fun bits hb k =>
    Nat.lt_of_lt_of_le (lane_lt bits value k) (Nat.pow_le_pow_right (by decide) hb)
  unfold Distributor.write
  split
  · exact wf
  · rename_i r _
    cases r <;> simp only [Distributor.writeRegister, Register.span]
    case generate =>
      intro b n
      obtain ⟨hp, hr, ht, hs, hu, he⟩ := wf b n
      simp only [Distributor.send]
      split
      · exact ⟨hp, hr, ht, hs, Nat.or_lt_two_pow hu (and_everyone_lt s _), he⟩
      · exact ⟨hp, hr, ht, hs, hu, he⟩
    all_goals first
      | exact wf
      | exact modify_wellFormed wf fun k i hi =>
          apply_wellFormed s _ _ (narrow _ (by decide) k) hi

/-- Nor does a device or an acknowledgement. -/
theorem events_wellFormed {s : Distributor} (wf : s.WellFormed) (cpu n source : Nat)
    (level : Bool) :
    (s.setLine cpu n level).WellFormed ∧ (s.acknowledged cpu n source).WellFormed ∧
      (s.deactivated cpu n).WellFormed ∧ (s.received cpu).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine modify_wellFormed wf fun k i ⟨hp, hr, ht, hs, hu, he⟩ => ?_
  · exact ⟨hp, hr, ht, hs, hu, he⟩
  · exact ⟨hp, hr, ht, Nat.xor_lt_two_pow hs (Nat.lt_of_le_of_lt Nat.and_le_left hs), hu, he⟩
  · exact ⟨hp, hr, ht, hs, hu, he⟩
  · exact ⟨hp, hr, ht, Nat.or_lt_two_pow hs hu, Nat.two_pow_pos _, he⟩

end Odo.Spec.Distributor
