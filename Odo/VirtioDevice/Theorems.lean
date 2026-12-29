-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioDevice.Refinement

/-!
# Virtio device formats: theorems
-/

namespace Odo.Spec.VirtioDevice

open Odo.Spec.Decode (Width)

/-! ## What holds -/

/-- A number of `count` bytes is below 256^count. -/
theorem number_lt (bytes : List UInt8) : ∀ (count start : Nat),
    number bytes start count < 256 ^ count
  | 0, _ => Nat.one_pos
  | count + 1, start => by
    have ih := number_lt bytes count (start + 1)
    have hb := (bytes[start]?.getD 0).toNat_lt
    simp only [number, Nat.pow_succ]
    omega

/-- A number put in a configuration space reads back, at whatever offset it was
put and whatever surrounds it. -/
theorem number_encode : ∀ (count v : Nat) (before after : List UInt8), v < 256 ^ count →
    number (before ++ encode count v ++ after) before.length count = v
  | 0, v, _, _, h => (Nat.lt_one_iff.mp h).symm
  | count + 1, v, before, after, h => by
    have ih := number_encode count (v / 256) (before ++ [UInt8.ofNat v]) after
      (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h))
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at ih
    simp only [number, encode, List.append_assoc, List.cons_append, ih]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some, UInt8.toNat_ofNat']
    omega

/-- A block header parses exactly when it is long enough: no request type is
left without an answer. -/
theorem parseBlock_total (bytes : List UInt8) :
    (∃ r, parseBlock bytes = .ok r) ↔ blockHeader ≤ bytes.length := by
  unfold parseBlock
  split
  · rename_i h
    exact ⟨fun ⟨_, hr⟩ => (nomatch hr), fun hl => absurd h (Nat.not_lt.mpr hl)⟩
  · rename_i h
    refine ⟨fun _ => Nat.le_of_not_lt h, fun _ => ?_⟩
    simp only
    split <;> exact ⟨_, rfl⟩

/-- An allowed transfer stays inside the device. -/
theorem transfer_in_capacity {capacity sector length : Nat}
    (h : transferOk capacity sector length = true) :
    512 * sector + length ≤ 512 * capacity := by
  simp only [transferOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

/-- Every sector that a request reads or writes is one that the device has. -/
theorem action_in_capacity {capacity readable writable : Nat} {bytes : List UInt8}
    {sector length : Nat}
    (h : blockAction capacity bytes readable writable = .read sector length ∨
      blockAction capacity bytes readable writable = .write sector length) :
    512 * sector + length ≤ 512 * capacity := by
  unfold blockAction at h
  repeat' split at h
  all_goals first
    | (rcases h with h | h <;> cases h; done)
    | (rename_i ht; rcases h with h | h <;> cases h <;> exact transfer_in_capacity ht)

/-- No request moves more than the device told its driver, however often it names the same memory. -/
theorem action_limited {capacity readable writable : Nat} {bytes : List UInt8}
    {sector length : Nat}
    (h : blockAction capacity bytes readable writable = .read sector length ∨
      blockAction capacity bytes readable writable = .write sector length) :
    length ≤ longestTransfer := by
  have limited {sector length : Nat} (ht : transferOk capacity sector length = true) :
      length ≤ longestTransfer := by
    simp only [transferOk, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.2
  unfold blockAction at h
  repeat' split at h
  all_goals first
    | (rcases h with h | h <;> cases h; done)
    | (rename_i ht; rcases h with h | h <;> cases h <;> exact limited ht)

/-- A frame that a device takes is all in the buffers that its driver gave, after the header, and
has a length that a frame can have. -/
theorem sent_in_buffers {bytes : List UInt8} {readable writable length : Nat}
    (h : networkAction bytes readable writable = .send length) :
    networkHeader + length = readable ∧ shortestFrame ≤ length ∧ length ≤ longestFrame := by
  unfold networkAction at h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hs
    cases h
    unfold networkHeader shortestFrame at *
    omega
  · cases h

/-- An accepted packet comes from the guest that sent it, and its length is a
32-bit number. -/
theorem parseSocket_sound {guest : Nat} {bytes : List UInt8} {p : SocketHeader}
    (h : parseSocket guest bytes = .ok p) : p.source = guest ∧ p.length < 2 ^ 32 := by
  unfold parseSocket at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hg
  split at h
  · cases h
  · cases h
    exact ⟨Decidable.not_not.mp hg, number_lt bytes 4 24⟩

end Odo.Spec.VirtioDevice
