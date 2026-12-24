-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Lanes
import Odo.Spec.Power
import tests.WordVectors

/-!
# Power call vectors

Prints inputs of the core's five functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`argument`, 1 is `outcome`, 2 is `next`, 3 is `resumed` and 4 is `starts`, each
with its words in the core's order.
-/

open Odo Odo.Spec Odo.Spec.Power WordVectors

/-- The number of a state in the core's word. -/
def codeOf : Power → Nat
  | .off => 0
  | .on => 1
  | .suspended => 2
  | .pending => 3

/-- The word that holds these states. -/
def wordOf (s : State) : UInt64 :=
  .ofNat (Lanes.pack 2 s.length fun i => (s[i]?.map codeOf).getD 0)

/-- The word an outcome is answered with. -/
def outcomeWord : Outcome → UInt64
  | .answer value => value
  | .start .. => 0x100000000
  | .suspend => 0x100000001
  | .stop => 0x100000002
  | .shutdown => 0x100000003
  | .reset => 0x100000004

/-- 64 KiB of RAM at 1 GiB. -/
def ram : MemoryMap.Map := [⟨⟨⟨0x40000000⟩, 0x10000⟩, .ram⟩]

/-- Every identifier answered, and its neighbours and near misses. -/
def identifiers : List UInt64 :=
  ([0x84000000, 0xc4000000, 0x80000000] : List UInt64).flatMap (fun base =>
    (List.range 12).map fun i => base + .ofNat i) ++
    [0, 0xffffffff, 0x83ffffff, 0x1c4000003, 0xffffffff84000008]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let systems : List State := [[.on], [.on, .off], [.on, .pending, .suspended, .off],
    List.replicate 31 .on ++ [.off], List.replicate 32 .pending]
  for id in identifiers do
    line 4 [id] (some (if Function.ofId? (id.toNat % 2 ^ 32) = some .cpuOn then 1 else 0))
    let near : List UInt64 := [0, 1, 3, 31, 32, 0xffffffff00000001]
    for x1 in near ++ identifiers do
      line 0 [id, x1] (some ((⟨id, x1, 0, 0⟩ : Call).argument x1).toNat)
      -- An identifier as an argument matters to the feature calls alone.
      let (entries, states) := if x1 ∈ near then
        (([0, 1, 0x40000000, 0x40000002, 0x4000fffc, 0x40010000, 0xff40000000] : List UInt64),
          systems)
      else ([0], systems.take 1)
      for x2 in entries do
        for s in states do
          let call : Call := ⟨id, x1, x2, 0⟩
          let entry := call.argument x2
          let in_ram := (MemoryMap.resolveRam ram ⟨entry⟩ 4).toOption.isSome
          let caller := s.length - 1
          let (after, outcome) := step ram s caller call
          let count := UInt64.ofNat s.length
          let word := outcomeWord outcome
          line 1 [id, x1, x2, wordOf s, count, if in_ram then 1 else 0] (some word.toNat)
          if word.toNat / 2 ^ 32 = 1 ∨ x2 = 0 then
            line 2 [word, wordOf s, count, .ofNat caller, call.argument x1]
              (some (wordOf after).toNat)
  for s in systems do
    for i in List.range 34 do
      let count := UInt64.ofNat s.length
      line 3 [wordOf s, count, .ofNat i, 3] (some (wordOf (arrived s i)).toNat)
      line 3 [wordOf s, count, .ofNat i, 2] (some (wordOf (woken s i)).toNat)
