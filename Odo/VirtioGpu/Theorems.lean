-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioGpu.Spec
import Odo.VirtioDevice.Theorems

/-!
# The screen device's commands: theorems
-/

namespace Odo.Spec.VirtioGpu

open Odo.Spec.VirtioDevice (number encode number_lt number_encode)

/-- A number is as long as it says. -/
theorem length_encode : ∀ (count v : Nat), (encode count v).length = count
  | 0, _ => rfl
  | count + 1, v => by simp [encode, length_encode count]

/-- Words take four bytes each. -/
theorem length_bytesOf (words : List Nat) : (bytesOf words).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons w rest ih =>
    simp only [bytesOf, List.flatMap_cons, List.length_append, length_encode, List.length_cons] at ih ⊢
    omega

/-- Each word reads back. -/
theorem word_bytesOf {words : List Nat} {i : Nat} (hi : i < words.length)
    (hw : words[i] < 2 ^ 32) : word (bytesOf words) i = words[i] := by
  have hsplit : words = words.take i ++ words[i] :: words.drop (i + 1) := by simp
  have hbytes : bytesOf words =
      bytesOf (words.take i) ++ encode 4 words[i] ++ bytesOf (words.drop (i + 1)) := by
    conv => lhs; rw [hsplit]
    simp only [bytesOf, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hl : (bytesOf (words.take i)).length = 4 * i := by
    rw [length_bytesOf, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have h := number_encode 4 words[i] (bytesOf (words.take i)) (bytesOf (words.drop (i + 1))) hw
  rw [hl, ← hbytes] at h
  exact h

/-- Every word is below 2^32. -/
theorem word_lt (bytes : List UInt8) (i : Nat) : word bytes i < 2 ^ 32 := number_lt bytes 4 (4 * i)

private theorem header_length (code : Nat) (fence : Option Nat) :
    (header code fence).length = headerWords := by cases fence <;> rfl

private theorem header_lt {code : Nat} {fence : Option Nat} (hc : code < 2 ^ 32)
    (hf : ∀ n ∈ fence, n < 2 ^ 64) : ∀ w ∈ header code fence, w < 2 ^ 32 := by
  cases fence with
  | none => intro w hw; simp [header] at hw; omega
  | some n =>
    have := hf n rfl
    intro w hw
    simp [header] at hw
    omega

/-- The fence of an answer, and of a command, is the one it was given. -/
theorem fence_reads_back {code : Nat} {fence : Option Nat} (body : List Nat) (hc : code < 2 ^ 32)
    (hf : ∀ n ∈ fence, n < 2 ^ 64) : fence? (bytesOf (header code fence ++ body)) = fence := by
  have hh := header_lt hc hf
  have hw : ∀ i (hi : i < 6), word (bytesOf (header code fence ++ body)) i =
      (header code fence)[i]'(by rw [header_length]; exact hi) := by
    intro i hi
    have hi' : i < (header code fence).length := by rw [header_length]; exact hi
    have hget : (header code fence ++ body)[i]'(by simp; omega) = (header code fence)[i] :=
      List.getElem_append_left hi'
    rw [word_bytesOf (by simp; omega) (by rw [hget]; exact hh _ (List.getElem_mem hi')), hget]
  have hl : 4 * headerWords ≤ (bytesOf (header code fence ++ body)).length := by
    rw [length_bytesOf, List.length_append, header_length]
    omega
  unfold fence?
  rw [hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)]
  cases fence with
  | none => simp [header]
  | some n =>
    have h1 : Nat.testBit 1 0 = true := by decide
    rw [ite_eq_left ⟨hl, by simp [header]⟩]
    simp only [header, List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq]
    omega

/-- A driver is answered with the fence of its command, which is how it knows which command
is done. -/
theorem answer_fence (a : Answer) {bytes : List UInt8} :
    fence? (a.bytes (fence? bytes)) = fence? bytes := by
  refine fence_reads_back _ ?_ fun n hn => ?_
  · cases a with
    | refused why => cases why <;> decide
    | _ => simp [Answer.code]
  · unfold fence? at hn
    split at hn
    · have := word_lt bytes 2
      have := word_lt bytes 3
      cases hn
      omega
    · cases hn

/-- Whatever a driver writes, it says one thing: a command that makes sense by itself is
read as itself, with any fence and whatever follows it. -/
theorem parse_bytes {c : Command} {fence : Option Nat} (h : c.Valid)
    (hf : ∀ n ∈ fence, n < 2 ^ 64) : parse c.queue (c.bytes fence) = .ok c := by
  obtain ⟨hb, hc⟩ := h
  have hcode : c.code < 2 ^ 32 := by cases c <;> simp [Command.code]
  have hall : ∀ w ∈ header c.code fence ++ c.body, w < 2 ^ 32 := fun w hw =>
    (List.mem_append.mp hw).elim (header_lt hcode hf w) (hb w)
  have hlen : (c.bytes fence).length = 4 * (headerWords + c.body.length) := by
    rw [Command.bytes, length_bytesOf, List.length_append, header_length]
  have hw : ∀ i (hi : i < (header c.code fence ++ c.body).length),
      word (c.bytes fence) i = (header c.code fence ++ c.body)[i] := fun i hi =>
    word_bytesOf hi (hall _ (List.getElem_mem hi))
  have hfield : ∀ i (hi : i < c.body.length), word (c.bytes fence) (headerWords + i) = c.body[i] := by
    intro i hi
    rw [hw _ (by rw [List.length_append, header_length]; omega),
      List.getElem_append_right (by rw [header_length]; omega)]
    simp [header_length]
  have h0 : word (c.bytes fence) 0 = c.code := by
    rw [hw 0 (by simp [header_length, headerWords]; omega)]; cases fence <;> simp [header]
  have h1 : ¬ 2 ≤ word (c.bytes fence) 1 := by
    rw [hw 1 (by simp [header_length, headerWords]; omega)]; cases fence <;> simp [header]
  have hs : ∀ n, ¬ headerWords + n < headerWords := fun n => by omega
  unfold parse
  simp only [h0, h1, hlen, ite_false]
  cases c with
  | screenSize => simp [Command.queue, Command.code, Command.body]
  | create picture format width height =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body])
    have f1 := hfield 1 (by simp [Command.body])
    have f2 := hfield 2 (by simp [Command.body])
    have f3 := hfield 3 (by simp [Command.body])
    simp only [Command.body, List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1 f2 f3
    cases format <;>
      simp_all [Command.queue, Command.code, Command.body, Format.code, Format.ofCode?]
  | copy part offset picture =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body, Rectangle.words])
    have f1 := hfield 1 (by simp [Command.body, Rectangle.words])
    have f2 := hfield 2 (by simp [Command.body, Rectangle.words])
    have f3 := hfield 3 (by simp [Command.body, Rectangle.words])
    have f4 := hfield 4 (by simp [Command.body, Rectangle.words])
    have f5 := hfield 5 (by simp [Command.body, Rectangle.words])
    have f6 := hfield 6 (by simp [Command.body, Rectangle.words])
    simp only [Command.body, Rectangle.words, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1 f2 f3 f4 f5 f6
    simp only [Command.queue, Command.code, Command.body, Rectangle.words, Nat.add_zero, f0, f1, f2, f3, f4,
      f5, f6, Nat.mod_add_div, hc, List.length_append, List.length_cons, List.length_nil]
    simp
  | «show» part picture =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body, Rectangle.words])
    have f1 := hfield 1 (by simp [Command.body, Rectangle.words])
    have f2 := hfield 2 (by simp [Command.body, Rectangle.words])
    have f3 := hfield 3 (by simp [Command.body, Rectangle.words])
    have f4 := hfield 4 (by simp [Command.body, Rectangle.words])
    have f5 := hfield 5 (by simp [Command.body, Rectangle.words])
    simp only [Command.body, Rectangle.words, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1 f2 f3 f4 f5
    have hp : picture ≠ 0 := by
      intro h0
      simp [Command.check, h0] at hc
    simp [Command.queue, Command.code, Command.body, hs, Rectangle.words, f0, f1, f2, f3, f4, f5, hp, hc]
  | refresh part picture =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body, Rectangle.words])
    have f1 := hfield 1 (by simp [Command.body, Rectangle.words])
    have f2 := hfield 2 (by simp [Command.body, Rectangle.words])
    have f3 := hfield 3 (by simp [Command.body, Rectangle.words])
    have f4 := hfield 4 (by simp [Command.body, Rectangle.words])
    simp only [Command.body, Rectangle.words, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1 f2 f3 f4
    simp [Command.queue, Command.code, Command.body, hs, Rectangle.words, f0, f1, f2, f3, f4, hc]
  | blank =>
    have f4 := hfield 4 (by simp [Command.body])
    have f5 := hfield 5 (by simp [Command.body])
    simp only [Command.body, List.getElem_cons_succ, List.getElem_cons_zero] at f4 f5
    simp [Command.queue, Command.code, Command.body, hs, f4, f5]
  | forget picture | detach picture =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body])
    simp only [Command.body, List.getElem_cons_zero] at f0
    simp [Command.queue, Command.code, Command.body, hs, f0, hc]
  | attach picture pieces =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body])
    have f1 := hfield 1 (by simp [Command.body])
    simp only [Command.body, List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1
    simp [Command.queue, Command.code, Command.body, hs, f0, f1, hc]
  | pointer x y picture hotX hotY =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body])
    have f1 := hfield 1 (by simp [Command.body])
    have f2 := hfield 2 (by simp [Command.body])
    have f4 := hfield 4 (by simp [Command.body])
    have f5 := hfield 5 (by simp [Command.body])
    have f6 := hfield 6 (by simp [Command.body])
    simp only [Command.body, List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1 f2 f4 f5 f6
    simp [Command.queue, Command.code, Command.body, hs, f0, f1, f2, f4, f5, f6]
  | movePointer x y =>
    have f0 : word _ headerWords = _ := hfield 0 (by simp [Command.body])
    have f1 := hfield 1 (by simp [Command.body])
    have f2 := hfield 2 (by simp [Command.body])
    simp only [Command.body, List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1 f2
    simp [Command.queue, Command.code, Command.body, hs, f0, f1, f2]

private theorem check_eq {c d : Command} (h : c.check = .ok d) : c = d := by
  cases c <;> simp only [Command.check] at h <;> (repeat' split at h) <;>
    first | (cases h; rfl) | cases h

/-- A command that is accepted came by its own queue, makes sense by itself, and each of its
numbers fits its field. -/
theorem parse_valid {queue : Queue} {bytes : List UInt8} {c : Command}
    (h : parse queue bytes = .ok c) : c.queue = queue ∧ c.Valid := by
  have w := word_lt bytes
  unfold parse at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (have hd := check_eq h
       subst hd
       refine ⟨rfl, ?_, h⟩
       simp only [Command.body, Rectangle.words, List.cons_append, List.nil_append, List.mem_cons,
         List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
       (try rename Format => f; cases f)
       all_goals try simp only [Format.code]
       all_goals
         have := w (headerWords + 0); have := w (headerWords + 1); have := w (headerWords + 2)
         have := w (headerWords + 3); have := w (headerWords + 4); have := w (headerWords + 5)
         have := w (headerWords + 6); omega)
    | (injection h with h
       subst h
       refine ⟨rfl, ?_, rfl⟩
       simp only [Command.body, List.mem_cons, List.not_mem_nil, or_false, false_implies,
         implies_true, forall_eq_or_imp, forall_eq]
       try
         have := w (headerWords + 1); have := w (headerWords + 2); have := w (headerWords + 4)
         have := w (headerWords + 5); have := w (headerWords + 6); omega)

/-- A driver tells each refusal from success: its answer is one of the standard's errors. -/
theorem refusal_is_an_error (why : Refusal) : 0x1200 ≤ why.code ∧ why.code ≤ 0x1205 := by
  cases why <;> decide

/-- An answer is a header alone, but the one about the screen's size, which has 408 bytes. -/
theorem answer_length (a : Answer) (fence : Option Nat) :
    (a.bytes fence).length = match a with | .screenSize .. => 408 | _ => 24 := by
  rw [Answer.bytes, length_bytesOf, List.length_append, header_length]
  cases a <;> rfl

end Odo.Spec.VirtioGpu
