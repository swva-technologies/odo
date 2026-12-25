-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Manifest
import tests.WordVectors

/-!
# Manifest row vectors

Prints inputs of the core's row functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  The functions that
find the tables are replayed with whole manifests, by
`tests/WholeManifestVectors.lean`.

The specification checks a row against a manifest and the core against the
numbers it needs from one, so each vector is made from a manifest with those
numbers.
-/

open Odo.Spec.Manifest WordVectors

/-- The word the core answers with. -/
def answer : Except Refusal Nat → Option Nat
  | .ok n => some n
  | .error r => some (2 ^ 63 + r.code)

/-- A manifest with this many programs and machines, and nothing else. -/
def sized (programs machines : Nat) : Manifest where
  domains := []
  images := []
  programs := .replicate programs ⟨0, 0, ⟨0, 0, 0, 0⟩⟩
  machines := .replicate machines ⟨0, 0, 0⟩
  vcpus := []
  regions := []
  shares := []
  interrupts := []
  channels := []

/-- `sized`, with this many domains and images. -/
def stocked (domains images programs machines : Nat) : Manifest :=
  { sized programs machines with
    domains := .replicate domains ⟨0, 0⟩
    images := .replicate images ⟨0, 0, 0, 0, 0⟩ }

/-- Two programs whose labels these are, 0 and 1. -/
def labelled (a b : UInt64) (more : Nat) : Manifest :=
  { sized 0 0 with
    domains := [⟨a, 0⟩, ⟨b, 0⟩]
    programs := ⟨0, 0, ⟨0, 0, 0, 0⟩⟩ :: ⟨1, 0, ⟨0, 0, 0, 0⟩⟩ ::
      .replicate more ⟨1, 0, ⟨0, 0, 0, 0⟩⟩ }

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for n in [1, 2, 31, 32] do
    for w in around [3, 1] do
      if let [label, reach] := w then
        line 0 [.ofNat n, label, reach]
          (answer ((stocked n 0 0 0).domain 0 ⟨label, reach⟩))
  for a in [0, 1, 2, 3] do
    for b in [0, 1, 2, 3] do
      for j in [0, 1, 31] do
        for reach in [0, 1, 2, 3, 0x80000000, 0x7fffffff, 0xffffffff] do
          line 2 [a, reach, .ofNat j, b] (answer (flow 0 (⟨a, reach⟩, ⟨b, 0⟩, j)))
  for w in around [7, 9] do
    if let [lowest, item] := w then
      line 3 w (answer (image lowest.toNat ⟨item, 0, 0, 0, 0⟩))
  -- What each core was given before, core 0 in the low 16 bits.
  for used in [0, 500, 749, 750, 751, 1000, 0x2ee0000, 0x2ef0000, 0x2ee00000000, 0x3e803e802ee03e8,
      0x3e802ee03e803e8, 0x2ee03e803e803e8, 0x3e803e803e803e8] do
    for w in around [1, 2, 3, 200, 250, 1000] do
      if let [domain, image, core, priority, budget, period] := w then
        let run := ⟨core, priority, budget, period⟩
        if used = 750 || used = 0x3e803e802ee03e8 then
          line 4 ([used, 2, 3] ++ w)
            (answer ((stocked 2 3 0 0).program used.toNat ⟨domain, image, run⟩))
        if domain = 1 && image = 2 then
          line 6 ([used, 2, 1, core, priority, budget, period])
            (answer ((sized 0 2).vcpu used.toNat ⟨1, run⟩))
  for (budget, period) in [(1, 0x40000000000000), (0x40000000000000, 0x40000000000000),
      (0x40000000000001, 0x40000000000001), (1, 1), (1, 3), (2, 3), (1, 1001)] do
    line 6 [0, 1, 0, 0, 0, budget, period]
      (answer ((sized 0 1).vcpu 0 ⟨0, ⟨0, 0, budget, period⟩⟩))
  for w in around [2, 3, 1, 2] do
    if let [lowest, monitor, image, flags] := w then
      line 5 [lowest, 4, 2, monitor, image, flags]
        (answer ((stocked 0 2 4 0).machine lowest.toNat ⟨monitor, image, flags⟩))
  for w in around [0x5000, 0x6000, 0x2000, 1, 1, 2] do
    if let [lowest, base, length, use, guest, owner] := w then
      line 7 [lowest, 2, 3, base, length, use, guest, owner]
        (answer ((sized 2 3).region lowest.toNat ⟨base, length, use, guest, owner⟩))
  for base in [0xffffffe000, 0xfffffff000, 0x10000000000] do
    for length in [0x1000, 0x2000, 0x10000000000, 0xfffffffffffff000] do
      line 7 [0, 1, 1, base, length, 0, 0, 0]
        (answer ((sized 1 1).region 0 ⟨base, length, 0, 0, 0⟩))
  for w in around [40, 200, 1, 2] do
    if let [lowest, number, guest, owner] := w then
      line 8 [lowest, 2, 3, number, guest, owner]
        (answer ((sized 2 3).interrupt lowest.toNat ⟨number, guest, owner⟩))
  -- The region belongs to program 0, or to machine 0 whose monitor that is.
  for a in [0, 1, 2, 3] do
    for b in [0, 1, 2, 3] do
      for write in [0, 1, 2] do
        for use in [0, 1, 2, 3] do
          for guest in [0, 1] do
            for flags in if guest = 1 then [0, 1, 2, 3] else [0] do
              let m := { labelled a b 2 with
                machines := [⟨0, 0, flags⟩]
                regions := .replicate 3 ⟨0, 0, use, guest, 0⟩ }
              for (lowest, region, program) in [(0x201, 2, 1), (0x202, 2, 1), (0, 3, 1),
                  (0, 0, 4), (0x101, 1, 3)] do
                line 1 [lowest, 4, 3, region, program, write, use, guest, flags, a,
                    m.labelOf program.toNat]
                  (answer (m.share lowest.toNat ⟨region, program, write⟩))
      for signal in [0, 1, 2] do
        let m := labelled a b 2
        for (lowest, source, target) in [(0, 0, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1), (0, 1, 0),
            (0, 1, 1), (0, 0, 4), (0, 4, 0), (0x401, 2, 0), (0, 0xffffffffffffffff, 1)] do
          line 9 [lowest, 4, source, target, signal, m.labelOf source.toNat,
              m.labelOf target.toNat]
            (answer (m.channel lowest.toNat ⟨source, target, signal⟩))
