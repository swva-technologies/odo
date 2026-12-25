-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.MemoryMap

/-!
# Power calls: specification

The calls a guest makes to start and stop its processors, and itself: the
Power State Coordination Interface 1.1 (Arm DEN 0022), carried by the SMC
Calling Convention 1.1 (Arm DEN 0028).  A guest makes them with `HVC` or
`SMC`; the function identifier is in `W0` and the arguments in `X1` to `X3`.

A function identifier with bit 30 clear is a 32-bit call, whose arguments are
the low halves of their registers.  Everything mandatory is here, and what is
left out answers `notSupported`, which is also what `PSCI_FEATURES` says of it.

`step` is the machine over the power state of every virtual processor.  It is
total: every call has an answer in every state.  It decides, and an `Outcome`
tells the monitor what to do.

Choices the standard leaves open:

* A suspend request is a wait for an interrupt whatever state it names.  The
  standard lets an implementation enter a shallower state than the one asked
  for, and return as if a wake-up had come first.
* Processor `i` has affinity `i`, all in `Aff0`; there are at most 256.
* `AFFINITY_INFO` answers level 0 only, as version 1.0 onwards permits.
* The kernel answers a guest's calling-convention discovery itself (seLe4n's
  plan, VZ6.13).  The answers here are the monitor's, for one it is handed.
-/

namespace Odo.Spec.Power

open Odo.Spec.MemoryMap (Map resolveRam)

/-- The power state of one virtual processor. -/
inductive Power where
  /-- It runs, and may make a call. -/
  | on
  /-- It is on, and waits for an interrupt. -/
  | suspended
  /-- It is off. -/
  | off
  /-- It was asked to start and has not run yet. -/
  | pending
  deriving DecidableEq, Repr

/-- The functions answered. -/
inductive Function where
  /-- `PSCI_VERSION`. -/
  | version
  /-- `CPU_SUSPEND`. -/
  | cpuSuspend
  /-- `CPU_OFF`. -/
  | cpuOff
  /-- `CPU_ON`. -/
  | cpuOn
  /-- `AFFINITY_INFO`. -/
  | affinityInfo
  /-- `MIGRATE_INFO_TYPE`. -/
  | migrateInfoType
  /-- `SYSTEM_OFF`. -/
  | systemOff
  /-- `SYSTEM_RESET`. -/
  | systemReset
  /-- `PSCI_FEATURES`. -/
  | features
  /-- `SMCCC_VERSION`. -/
  | conventionVersion
  /-- `SMCCC_ARCH_FEATURES`. -/
  | conventionFeatures
  deriving DecidableEq, Repr

/-- The function a 32-bit identifier names.  Only three have a 64-bit form. -/
def Function.ofId? : Nat → Option Function
  | 0x84000000 => some .version
  | 0x84000001 | 0xc4000001 => some .cpuSuspend
  | 0x84000002 => some .cpuOff
  | 0x84000003 | 0xc4000003 => some .cpuOn
  | 0x84000004 | 0xc4000004 => some .affinityInfo
  | 0x84000006 => some .migrateInfoType
  | 0x84000008 => some .systemOff
  | 0x84000009 => some .systemReset
  | 0x8400000a => some .features
  | 0x80000000 => some .conventionVersion
  | 0x80000001 => some .conventionFeatures
  | _ => none

/-- Whether a function belongs to the calling convention, not to PSCI. -/
def Function.isConvention : Function → Bool
  | .conventionVersion | .conventionFeatures => true
  | _ => false

/-- The error codes. -/
inductive Error where
  /-- The function, or the feature asked about, is not there. -/
  | notSupported
  /-- An argument names no processor or no level that is answered. -/
  | invalidParameters
  /-- The processor to start is already on. -/
  | alreadyOn
  /-- The processor to start is already starting. -/
  | onPending
  /-- The entry point is not an instruction in RAM. -/
  | invalidAddress
  deriving DecidableEq, Repr

/-- An error's code, a negative number in two's complement. -/
def Error.code : Error → UInt64
  | .notSupported => -1
  | .invalidParameters => -2
  | .alreadyOn => -4
  | .onPending => -5
  | .invalidAddress => -9

/-- What the monitor does about a call. -/
inductive Outcome where
  /-- Return this value in `X0`. -/
  | answer (value : UInt64)
  /-- Start processor `target` at `entry` with `context` in its `X0`, and
  return success to the caller. -/
  | start (target : Nat) (entry context : UInt64)
  /-- Hold the caller until an interrupt, then return success to it. -/
  | suspend
  /-- Stop the caller; the call does not return. -/
  | stop
  /-- Stop the whole guest. -/
  | shutdown
  /-- Stop the whole guest and start it again. -/
  | reset
  deriving DecidableEq, Repr

/-- A call: the four registers it arrives in. -/
structure Call where
  /-- The function identifier, in the low half. -/
  x0 : UInt64
  /-- The first argument. -/
  x1 : UInt64
  /-- The second argument. -/
  x2 : UInt64
  /-- The third argument. -/
  x3 : UInt64
  deriving DecidableEq, Repr

/-- The function identifier: the low half of `X0`. -/
def Call.id (c : Call) : Nat := c.x0.toNat % 2 ^ 32

/-- An argument as the call's convention passes it. -/
def Call.argument (c : Call) (x : UInt64) : UInt64 :=
  if c.id / 2 ^ 30 % 2 = 1 then x else x &&& 0xffffffff

/-- What `AFFINITY_INFO` says of a processor.  A suspended one is on. -/
def Power.info : Power → UInt64
  | .on | .suspended => 0
  | .off => 1
  | .pending => 2

/-- An entry point must be an aligned instruction in the guest's RAM. -/
def entryOk (m : Map) (entry : UInt64) : Bool :=
  entry.toNat % 4 == 0 && (resolveRam m ⟨entry⟩ 4).toOption.isSome

/-- Every processor's power state; the position is its number. -/
abbrev State := List Power

/-- `CPU_ON`: the target is judged first, then the entry point, then the
target's state. -/
def cpuOn (m : Map) (s : State) (target entry context : UInt64) : State × Outcome :=
  match s[target.toNat]? with
  | none => (s, .answer Error.invalidParameters.code)
  | some p =>
    if entryOk m entry then
      match p with
      | .off => (s.set target.toNat .pending, .start target.toNat entry context)
      | .pending => (s, .answer Error.onPending.code)
      | .on | .suspended => (s, .answer Error.alreadyOn.code)
    else (s, .answer Error.invalidAddress.code)

/-- `AFFINITY_INFO`. -/
def affinityInfo (s : State) (target level : UInt64) : UInt64 :=
  match s[target.toNat]? with
  | none => Error.invalidParameters.code
  | some p => if level = 0 then p.info else Error.invalidParameters.code

/-- `PSCI_FEATURES`: 0 for a power function that is answered and for the
convention's version call, which is how a guest learns that the convention's
version can be asked.  For `CPU_SUSPEND` that 0 also says that its argument
has the original format and that the platform coordinates. -/
def features (id : Nat) : UInt64 :=
  match Function.ofId? id with
  | some f => if f.isConvention && f != .conventionVersion then Error.notSupported.code else 0
  | none => Error.notSupported.code

/-- `SMCCC_ARCH_FEATURES`: 0 for the convention's own calls. -/
def conventionFeatures (id : Nat) : UInt64 :=
  match Function.ofId? id with
  | some f => if f.isConvention then 0 else Error.notSupported.code
  | none => Error.notSupported.code

/-- Processor `caller` makes a call. -/
def step (m : Map) (s : State) (caller : Nat) (c : Call) : State × Outcome :=
  match Function.ofId? c.id with
  | none => (s, .answer Error.notSupported.code)
  | some .version => (s, .answer 0x10001)
  | some .cpuSuspend => (s.set caller .suspended, .suspend)
  | some .cpuOff => (s.set caller .off, .stop)
  | some .cpuOn => cpuOn m s (c.argument c.x1) (c.argument c.x2) (c.argument c.x3)
  | some .affinityInfo => (s, .answer (affinityInfo s (c.argument c.x1) (c.argument c.x2)))
  -- No trusted operating system needs migrating.
  | some .migrateInfoType => (s, .answer 2)
  | some .systemOff => (s.map fun _ => .off, .shutdown)
  | some .systemReset => (s.map fun _ => .off, .reset)
  | some .features => (s, .answer (features (c.argument c.x1).toNat))
  | some .conventionVersion => (s, .answer 0x10001)
  | some .conventionFeatures => (s, .answer (conventionFeatures (c.argument c.x1).toNat))

/-- A processor runs its first instruction after a start. -/
def arrived (s : State) (i : Nat) : State :=
  if s[i]? = some .pending then s.set i .on else s

/-- An interrupt ends a processor's suspension. -/
def woken (s : State) (i : Nat) : State :=
  if s[i]? = some .suspended then s.set i .on else s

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
