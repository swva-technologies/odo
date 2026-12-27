-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement

/-!
# Data-abort syndrome: theorems
-/

namespace Odo.Spec.Decode

/-- A decoded register number names one of the 32 registers. -/
theorem decode_register_lt {esr : UInt64} {d : DataAbort} {a : Access}
    (h : decode esr = some d) (ha : d.access = some a) : a.register < 32 := by
  unfold decode at h
  split at h
  · cases h
    simp only [access?] at ha
    split at ha
    · cases ha; exact field_lt esr 16 5
    · cases ha
  · cases h

end Odo.Spec.Decode

namespace Odo.Refinement.Decode

open Odo.Spec.Decode

/-- The core ignores every other bit, reserved ones and 63:32 among them. -/
theorem decode_ignores (esr : UInt64) :
    Core.Decode.decode (esr &&& relevant) = Core.Decode.decode esr := by
  have h : ∀ m : UInt64, relevant &&& m = m → esr &&& relevant &&& m = esr &&& m := by
    intro m hm; rw [UInt64.and_assoc, hm]
  have hs : ((esr &&& relevant) >>> (26 : UInt64)) &&& (0x3f : UInt64) =
      (esr >>> (26 : UInt64)) &&& (0x3f : UInt64) := by
    rw [UInt64.shiftRight_and, UInt64.and_assoc]; rfl
  have hk : ∀ b : Bool, esr &&& relevant &&& (if b then 0x1c0 else 0x1ffc1c0) =
      esr &&& (if b then 0x1c0 else 0x1ffc1c0) := by
    intro b; cases b <;> exact h _ (by decide)
  unfold Core.Decode.decode
  simp only [hs, h 0x1000000 (by decide), h 0x3f (by decide), hk]

end Odo.Refinement.Decode
