-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioInput.Spec
import Odo.VirtioDevice.Theorems

/-!
# The keyboard and pointer devices: theorems
-/

namespace Odo.Spec.VirtioInput

open Odo.Spec.VirtioDevice (number encode number_lt number_encode)

private theorem length_encode : ∀ (count v : Nat), (encode count v).length = count
  | 0, _ => rfl
  | count + 1, v => by simp [encode, length_encode count]

private theorem numbers {type code value : Nat} (ht : type < 256 ^ 2) (hc : code < 256 ^ 2)
    (hv : value < 256 ^ 4) :
    let bytes := encode 2 type ++ encode 2 code ++ encode 4 value
    number bytes 0 2 = type ∧ number bytes 2 2 = code ∧ number bytes 4 4 = value := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using number_encode 2 type [] (encode 2 code ++ encode 4 value) ht
  · simpa [length_encode] using number_encode 2 code (encode 2 type) (encode 4 value) hc
  · simpa [length_encode] using number_encode 4 value (encode 2 type ++ encode 2 code) [] hv

private theorem signed_value {steps : Int} (h : -(2 ^ 31) ≤ steps ∧ steps < 2 ^ 31) :
    Event.ofNumbers.signed (steps % 2 ^ 32).toNat = steps := by
  unfold Event.ofNumbers.signed
  split <;> omega

/-- Every event that a device may say is read back as itself. -/
theorem parse_bytes {kind : Kind} {e : Event} (h : kind.says e = true) :
    parse kind e.bytes = .ok e := by
  have hl : e.bytes.length = eventSize := by simp [Event.bytes, length_encode, eventSize]
  have hcode : e.code < 256 ^ 2 := by
    cases e <;> cases kind <;>
      simp_all [Event.code, Kind.says, isKey, isButton] <;> (try split) <;> omega
  have htype : e.type < 256 ^ 2 := by cases e <;> simp [Event.type]
  have hvalue : e.value < 256 ^ 4 := by
    cases e with
    | key _ down => cases down <;> simp [Event.value]
    | wheel _ steps => simp only [Event.value]; omega
    | report => simp [Event.value]
    | across | downwards =>
      cases kind
      · simp [Kind.says] at h
      · have hp := of_decide_eq_true h
        simp only [Event.value, lastPlace] at hp ⊢
        omega
  obtain ⟨h1, h2, h3⟩ := numbers htype hcode hvalue
  have hof : Event.ofNumbers e.type e.code e.value = .ok e := by
    cases e with
    | report => rfl
    | key code down => cases down <;> rfl
    | across | downwards => rfl
    | wheel sideways steps =>
      have hs : -(2 ^ 31) ≤ steps ∧ steps < 2 ^ 31 := by
        cases kind
        · simp [Kind.says] at h
        · simpa [Kind.says] using h
      cases sideways <;>
        simp only [Event.type, Event.code, Event.value, Event.ofNumbers, signed_value hs] <;> rfl
  unfold parse
  simp only [hl, ne_eq, not_true_eq_false, ite_false]
  simp only [Event.bytes, h1, h2, h3, hof, h, ite_true]

/-- An accepted event is one that the device may say, and its numbers are those that were
sent: no two events share their bytes, and nothing in them is passed over. -/
theorem parse_sound {kind : Kind} {bytes : List UInt8} {e : Event}
    (h : parse kind bytes = .ok e) : kind.says e = true ∧ bytes.length = eventSize ∧
      e.type = number bytes 0 2 ∧ e.code = number bytes 2 2 ∧ e.value = number bytes 4 4 := by
  have hv := number_lt bytes 4 4
  unfold parse at h
  split at h
  · cases h
  rename_i hl
  split at h
  · cases h
  rename_i e' he
  split at h
  · rename_i hs
    cases h
    refine ⟨hs, Decidable.not_not.mp hl, ?_⟩
    unfold Event.ofNumbers at he
    repeat' split at he
    all_goals first
      | (cases he; done)
      | (cases he
         simp_all [Event.type, Event.code, Event.value, Event.ofNumbers.signed] <;>
           (try split) <;> omega)
  · cases h

private theorem byte_testBit (f : Nat → Bool) (b : Nat) (hb : b < 8) :
    ((List.range 8).foldl (fun sum b => sum + (f b).toNat * 2 ^ b) 0 % 256).testBit b = f b := by
  simp only [List.range, List.range.loop, List.foldl]
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;>
    cases f 4 <;> cases f 5 <;> cases f 6 <;> cases f 7 <;> rfl

/-- A bitmap has the bits it is made of, and no others. -/
theorem isSet_bitmap (count : Nat) (has : Nat → Bool) (code : Nat) :
    isSet (bitmap count has) code = (decide (code < 8 * count) && has code) := by
  unfold isSet bitmap
  by_cases h : code < 8 * count
  · have hd : code / 8 < count := by omega
    rw [List.getElem?_map, List.getElem?_range hd]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat', h, decide_true, Bool.true_and]
    have := byte_testBit (fun b => has (8 * (code / 8) + b)) (code % 8) (by omega)
    simp only [Nat.div_add_mod] at this
    exact this
  · have hd : count ≤ code / 8 := by omega
    rw [List.getElem?_eq_none (by simpa using hd)]
    simp [h]

/-- A device says only what it told its driver that it has. -/
theorem said_is_announced {kind : Kind} {e : Event} (h : kind.says e = true) (hr : e ≠ .report) :
    isSet (kind.answer 0x11 e.type) e.code = true := by
  cases kind <;> cases e <;>
    simp_all [Kind.says, Event.type, Event.code, Kind.answer, isSet_bitmap] <;>
    (try simp only [isKey, isButton, decide_eq_true_eq] at h) <;> (try split) <;> (try omega) <;>
    simp

/-- A key or a button that a device told its driver of is one that it may say. -/
theorem announced_is_said {kind : Kind} {code : Nat}
    (h : isSet (kind.answer 0x11 1) code = true) (pressed : Bool) :
    kind.says (.key code pressed) = true := by
  cases kind <;> simp_all [Kind.answer, isSet_bitmap, Kind.says]

/-- An answer has room in the configuration. -/
theorem answer_fits (kind : Kind) (select detail : Nat) :
    (kind.answer select detail).length ≤ longestAnswer := by
  cases kind <;> unfold Kind.answer <;> split <;> first
    | decide
    | simp [bitmap, longestAnswer]

/-- The configuration has its 136 bytes, whatever is asked. -/
theorem configuration_length (kind : Kind) (q : Question) : (configuration kind q).length = 136 := by
  have h := answer_fits kind q.select q.detail
  simp only [longestAnswer] at h
  simp only [configuration, List.length_append, List.length_cons, List.length_nil, length_encode,
    List.length_replicate, longestAnswer]
  omega

end Odo.Spec.VirtioInput
