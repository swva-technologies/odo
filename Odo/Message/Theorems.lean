-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Message.Refinement

/-!
# Messages between Odo's programs: theorems
-/

namespace Odo.Spec.Message

open Odo.Spec.Decode (Width)

/-- A first word gives back the halves it was made from. -/
theorem halves_pack {kind detail : Nat} (hk : kind < 2 ^ 32) (hd : detail < 2 ^ 32) :
    (pack kind detail).toNat % 2 ^ 32 = kind ∧ (pack kind detail).toNat / 2 ^ 32 = detail := by
  have : (pack kind detail).toNat = kind + detail * 2 ^ 32 := by
    unfold pack
    rw [UInt64.toNat_ofNat']
    omega
  omega

/-- A first word is made from its halves. -/
theorem pack_halves (w : UInt64) : pack (w.toNat % 2 ^ 32) (w.toNat / 2 ^ 32) = w := by
  have := w.toNat_lt
  unfold pack
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat']
  omega

/-- The high half of an access's first word names its width and direction. -/
theorem direction?_direction (width : Width) (write : Bool) :
    direction? (direction width write) = some (width, write) := by
  cases width <;> cases write <;> decide

/-- Nothing else names them. -/
theorem direction_of_direction? {detail : Nat} {width : Width} {write : Bool}
    (h : direction? detail = some (width, write)) : direction width write = detail := by
  unfold direction? at h
  repeat' split at h
  all_goals first | (cases h; rename_i hd; rw [hd]; rfl) | cases h

/-- An error's code names it. -/
theorem error?_code (e : OdoError) : error? e.code.toNat = some e := by cases e <;> decide

/-- Nothing else names it. -/
theorem code_of_error? {code : Nat} {e : OdoError} (h : error? code = some e) :
    e.code.toNat = code := by
  unfold error? at h
  repeat' split at h
  all_goals first | (cases h; rename_i hd; rw [hd]; rfl) | cases h

/-- **Round trip.**  A receiver gets every message a sender may send. -/
theorem message_roundTrip {m : Message} (h : m.Valid) : decode (encode m) = some m := by
  obtain ⟨hk, hd⟩ := halves_lt m
  obtain ⟨e1, e2⟩ := halves_pack hk hd
  have hf : (encode m).first = pack m.kind m.detail := by cases m <;> rfl
  have hi : (encode m).info = info := by cases m <;> rfl
  unfold decode
  rw [ite_eq_left hi, hf, e1, e2]
  cases m with
  | access address width write value =>
    have hv : if write then fits width value = true else value = 0 := h
    simp only [encode, read, Message.kind, Message.detail, direction?_direction, ite_true]
    rw [ite_eq_left ⟨trivial, hv⟩]
  | power function => simp [encode, read, Message.kind, Message.detail]
  | done => simp [encode, read, Message.kind, Message.detail]
  | refused e => simp [encode, read, Message.kind, Message.detail, error?_code]
  | trace event => simp [encode, read, Message.kind, Message.detail]

/-- What `read` accepts is what the words say, and nothing is left over. -/
theorem read_canonical {kind detail : Nat} {second third fourth : UInt64} {m : Message}
    (hd : detail < 2 ^ 32) (h : read kind detail second third fourth = some m) :
    m.Valid ∧ encode m = ⟨info, pack kind detail, second, third, fourth⟩ := by
  have hw : (UInt32.ofNat detail).toNat = detail := by
    rw [UInt32.toNat_ofNat']; omega
  unfold read at h
  split at h
  · subst kind
    split at h
    · cases h
    · rename_i width write hw
      rw [Option.ite_none_right_eq_some] at h
      obtain ⟨hc, h⟩ := h
      cases h
      refine ⟨hc.2, ?_⟩
      simp [encode, Message.kind, Message.detail, direction_of_direction? hw, hc.1]
  · split at h
    · subst kind
      cases h
      exact ⟨trivial, by simp [encode, Message.kind, Message.detail, hw]⟩
    · split at h
      · subst kind
        split at h
        · rename_i hc
          cases h
          exact ⟨trivial, by simp [encode, Message.kind, Message.detail, hc]⟩
        · cases h
      · split at h
        · subst kind
          split at h
          · rename_i hc
            obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
            exact ⟨trivial, by simp [encode, Message.kind, Message.detail, code_of_error? he, hc]⟩
          · cases h
        · split at h
          · subst kind
            cases h
            exact ⟨trivial, by simp [encode, Message.kind, Message.detail, hw]⟩
          · cases h

/-- **Canonical form.**  A frame is accepted only if it is the one frame that
carries a message a sender may send. -/
theorem decode_canonical {f : Frame} {m : Message} (h : decode f = some m) :
    m.Valid ∧ encode m = f := by
  unfold decode at h
  split at h
  · rename_i hi
    have hlt := f.first.toNat_lt
    obtain ⟨hv, he⟩ := read_canonical (by omega) h
    refine ⟨hv, ?_⟩
    rw [he, pack_halves, ← hi]
  · cases h

end Odo.Spec.Message
