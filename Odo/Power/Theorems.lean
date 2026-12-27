-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Power.Spec

/-!
# Power calls: theorems
-/

namespace Odo.Spec.Power

open Odo.Spec.MemoryMap (Map resolveRam)

/-- `CPU_ON` starts a processor exactly when it names one that is off, at an
entry point that is allowed. -/
theorem cpuOn_starts_iff {m : Map} {s : State} {target entry context : UInt64} :
    (cpuOn m s target entry context).2 = .start target.toNat entry context ↔
      s[target.toNat]? = some .off ∧ entryOk m entry = true := by
  unfold cpuOn
  split
  · simp_all
  · rename_i p hp
    split
    · cases p <;> simp_all
    · simp_all

/-- A start is asked for once: until the processor has run, a second `CPU_ON`
for it from any caller answers `onPending`. -/
theorem cpuOn_once {m : Map} {s : State} {target entry context entry' context' : UInt64}
    (h : (cpuOn m s target entry context).2 = .start target.toNat entry context)
    (he : entryOk m entry' = true) :
    cpuOn m (cpuOn m s target entry context).1 target entry' context' =
      ((cpuOn m s target entry context).1, .answer Error.onPending.code) := by
  obtain ⟨hoff, hok⟩ := cpuOn_starts_iff.mp h
  have hlt : target.toNat < s.length := (List.getElem?_eq_some_iff.mp hoff).1
  have hs : (cpuOn m s target entry context).1 = s.set target.toNat .pending := by
    simp only [cpuOn, hoff, hok, ite_true]
  rw [hs]
  simp only [cpuOn, List.getElem?_set_self hlt, he, ite_true]

/-- No call adds or removes a processor. -/
theorem step_length (m : Map) (s : State) (caller : Nat) (c : Call) :
    (step m s caller c).1.length = s.length := by
  unfold step
  split <;> try (first | rfl | exact List.length_set | exact List.length_map _)
  unfold cpuOn
  repeat' split
  all_goals first | rfl | exact List.length_set

/-- A call changes no processor but its caller and the one it starts, unless it
stops the whole guest. -/
theorem step_frame {m : Map} {s : State} {caller : Nat} {c : Call} {i : Nat}
    (hcaller : i ≠ caller)
    (hstart : ∀ e x, (step m s caller c).2 ≠ .start i e x)
    (hoff : (step m s caller c).2 ≠ .shutdown) (hreset : (step m s caller c).2 ≠ .reset) :
    (step m s caller c).1[i]? = s[i]? := by
  revert hstart hoff hreset
  unfold step
  split <;> intro hstart hoff hreset <;>
    first
    | rfl
    | exact List.getElem?_set_ne (Ne.symm hcaller)
    | exact absurd rfl hoff
    | exact absurd rfl hreset
    | skip
  revert hstart
  unfold cpuOn
  repeat' split
  all_goals intro hstart
  all_goals first
    | rfl
    | exact List.getElem?_set_ne fun h => hstart _ _ (by rw [h])

/-- What `PSCI_FEATURES` reports is what `step` answers: a function it calls
supported is never refused as unknown. -/
theorem features_sound {id : Nat} (h : features id = 0) : (Function.ofId? id).isSome := by
  unfold features at h
  split at h
  · simp_all
  · exact absurd h (by decide)

end Odo.Spec.Power
