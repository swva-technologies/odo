-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Spec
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
  machines := .replicate machines ⟨0, 0, 0, 0, 0, 0⟩
  vcpus := []
  regions := []
  shares := []
  interrupts := []
  channels := []
  desktops := []
  windows := []
  disks := []
  extents := []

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

/-- One window of a system with `desktops` desktops.  Its two machines' monitors
have the label `label`, and the screen's and the input's programs `screen` and
`input`. -/
def look (lowest : UInt64) (desktops : Nat)
    (machine name0 name1 color hears label screen input : UInt64) : IO Unit :=
  let m : Manifest := { sized 0 2 with
    domains := [⟨label, 0⟩, ⟨screen, 0⟩, ⟨input, 0⟩]
    programs := (List.range 3).map fun d => ⟨.ofNat d, 0, ⟨0, 0, 0, 0⟩⟩
    desktops := .replicate desktops ⟨1, 2⟩ }
  -- Without a desktop the specification has program 0 in its place.
  let desk := fun other => if desktops = 0 then label else other
  line 11 [lowest, 2, .ofNat desktops, machine, name0, name1, color, hears,
      m.labelOf (m.keeper 1 machine), desk screen, desk input]
    (answer (m.window lowest.toNat ⟨machine, 0, name0, name1, color, 0, 0, 0, hears⟩))

/-- The pictures of a window whose monitor is of domain 1, in a region of a system
with two.  Programs 0 to 2 are of the domains 0 to 2. -/
def shown (region width height slots use guest length owner : UInt64) : IO Unit :=
  let m : Manifest := { sized 0 0 with
    programs := (List.range 3).map fun d => ⟨.ofNat d, 0, ⟨0, 0, 0, 0⟩⟩
    machines := [⟨1, 0, 0, 0, 0, 0⟩]
    regions := .replicate 2 ⟨0, length, use, guest, owner⟩ }
  line 12 [2, region, width, height, slots, use, guest, length, m.domainOf owner.toNat, 1]
    (answer (m.pictures 0 ⟨0, region, 0, 0, 0, width, height, slots, 0⟩))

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
  for w in around [2, 3, 1, 2, 1, 2047, 0x20000000002] do
    if let [lowest, monitor, image, initramfs, commandLine, flags, address] := w then
      line 5 [lowest, 4, 2, monitor, image, initramfs, commandLine, flags, address]
        (answer ((stocked 0 2 4 0).machine lowest.toNat
          ⟨monitor, image, initramfs, commandLine, flags, address⟩))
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
                machines := [⟨0, 0, 0, 0, flags, 0⟩]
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
  for w in around [1, 2] do
    if let [screen, input] := w then
      line 10 [3, screen, input] (answer ((sized 3 0).desktop 0 ⟨screen, input⟩))
  -- Every character, in each place of a name that has one before it and none or
  -- one after it.
  for k in List.range 16 do
    for c in List.range 256 do
      for after in [0, 0x61] do
        let number := (256 ^ k - 1) / 255 * 0x61 + c * 256 ^ k + after * 256 ^ (k + 1)
        look 0 1 0 (.ofNat number) (.ofNat (number / 2 ^ 64)) 0xff00 0 0 3 0
  for w in around [1, 1, 0x6e65657267, 0, 0xff00, 1] do
    if let [lowest, machine, name0, name1, color, hears] := w then
      look lowest 1 machine name0 name1 color hears 1 3 0
  for label in [0, 1, 2, 3] do
    for screen in [0, 1, 2, 3] do
      for input in [0, 1, 2, 3] do
        for hears in [0, 1] do
          for desktops in [0, 1] do
            look 0 desktops 0 0x61 0 0 hears label screen input
  for w in around [1, 640, 480, 2] do
    if let [region, width, height, slots] := w then
      for length in [0x258000, 0x257fff] do
        shown region width height slots 1 0 length 1
  for (width, height, slots) in [(4096, 4096, 16), (1, 1, 1), (1, 1024, 1), (1, 1025, 1),
      (1920, 1080, 3), (4096, 4096, 1)] do
    for length in [0x1000, 0xfff, 0x2000, 0x17bb000, 0x17ba000, 0x4000000, 0x40000000,
        0x3ffff000] do
      shown 0 width height slots 1 0 length 1
  for use in [0, 1, 2, 3] do
    for guest in [0, 1] do
      for owner in [0, 1, 2] do
        shown 1 640 480 2 use guest 0x258000 owner
  for w in around [0x676e6f6c, 0x656d616e, 0xff, 4, 0x676e6f6c, 0x656d616e, 0xfe, 5] do
    if let [a, b, c, r, a', b', c', r'] := w then
      line 13 w (answer (alike 0 (⟨0, r, a, b, c, 0, 0, 0, 0⟩, ⟨1, r', a', b', c', 0, 0, 0, 0⟩)))
  for w in around [2, 4] do
    if let [address, other] := w then
      line 14 w (answer (apart 0 (⟨0, 0, 0, 0, 0, address⟩, ⟨0, 0, 0, 0, 0, other⟩)))
  for count in [0, 1, 2, 3, 4] do
    for w in around [1, 1] do
      if let [machine, owner] := w then
        line 15 [.ofNat count, machine, owner]
          (answer (tally machine.toNat count ⟨owner, ⟨0, 0, 0, 0⟩⟩))
    line 16 [.ofNat count] (answer (need (0 < count) .processors (.ok 0)))
  for w in around [3, 0x40000000000000] do
    if let [server, sectors] := w then
      line 19 [4, server, sectors] (answer ((sized 4 0).disk 0 ⟨server, sectors⟩))
  -- An extent of a disk of 1000 sectors, whose server has label `b`, for a machine of label `a`.
  let stored := fun (a b machine disk first count use access changes sectors : UInt64) =>
    let m := { labelled a b 0 with
      machines := [⟨0, 0, 0, 0, 0, 0⟩]
      disks := .replicate 2 ⟨1, sectors⟩ }
    line 20 [1, 2, machine, disk, first, count, use, access, changes, sectors, b,
        m.labelOf (m.keeper 1 machine)]
      (answer (m.extent 0 ⟨machine, disk, first, count, use, access, changes⟩))
  for w in around [0, 1, 900, 100, 1, 0] ++ around [0, 1, 500, 100, 2, 600] ++
      around [0, 1, 500, 100, 2, 400] do
    if let [machine, disk, first, count, access, changes] := w then
      stored 1 1 machine disk first count 0 access changes 1000
  for w in around [0, 1, 952, 2048, 1] do
    if let [machine, disk, first, count, use] := w then
      stored 1 1 machine disk first count use 0 0 3000
  for (first, count) in [(0, 0x40000000000000), (1, 0x40000000000000), (0x3fffffffffffff, 1),
      (0xffffffffffffffff, 2), (2, 0xffffffffffffffff)] do
    stored 2 2 0 0 first count 0 0 0 0x40000000000000
  for a in [0, 1, 2, 3] do
    for b in [0, 1, 2, 3] do stored a b 0 0 0 1 0 0 0 1
  -- Two extents that touch, in either order, of the same machine and disk or not, for the same use or
  -- not, and written, read or changed elsewhere.
  for w in around [5, 6, 100, 50, 1] do
    if let [machine, disk, first, count, use] := w then
      if first.toNat + count.toNat < 2 ^ 64 then
        for (first', count', changes') in [(150, 7, 93), (90, 10, 200), (0, 99, 270), (120, 1, 49),
            (0, 1000, 5000)] do
          for (access, access') in [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (0, 2)] do
            let (a, b) : Extent × Extent :=
              (⟨machine, disk, first, count, use, access, 220⟩,
                ⟨5, 6, first', count', 1, access', changes'⟩)
            for (x, y) in [(a, b), (b, a)] do
              line 21 [x.machine, x.disk, x.first, x.count, x.use, x.access, x.changes,
                  y.machine, y.disk, y.first, y.count, y.use, y.access, y.changes]
                (answer (separate 0 (x, y)))
  for flags in [0, 15, 16, 17, 239, 495, 511, 1024, 1040, 2031] do
    for count in [0, 1, 128] do
      for kept in [0, 1, 128] do
        let m := { sized 0 0 with
          extents := List.replicate count (⟨0, 0, 0, 0, 0, 0, 0⟩ : Extent)
            ++ List.replicate kept (⟨0, 0, 0, 0, 1, 0, 0⟩ : Extent) }
        line 22 [flags, .ofNat count, .ofNat kept]
          (answer (m.stored 0 (⟨0, 0, 0, 0, flags, 0⟩, 0)))
  -- A machine with each set of devices, and the beginnings and ends of their pools.
  for flags in [0, 47, 16, 48, 64, 96, 128, 160, 208, 256, 288, 464, 511,
      1024, 1056, 1040, 1072, 1535] do
    for address in [0, 2] do
      for pictures in [0, 0x400000] do
        let k : Machine := ⟨0, 0, 0, 0, flags, address⟩
        for size in [0, 1, 0x1000, 0x200000, 0x200001, 0x1000000, 0x1200000,
            0x1200001, 0x10000000] do
          line 18 [.ofNat size, flags, address, pictures]
            (answer (need (k.Enough pictures size) .ramSize (.ok 0)))
        for use in [0, 1] do
          for offset in [0, 0x1000, 0x200000, 0x201000, 0x7ff000, 0x800000, 0x801000, 0x9ff000, 0xa00000, 0xa01000,
              0xbff000, 0xc00000, 0xc01000, 0xdff000, 0xe00000, 0xe01000, 0xfff000,
              0x1000000, 0x1001000, 0x11ff000, 0x1200000, 0x1201000, 0x7fbffff000] do
            for length in [0x1000, 0x200000, 0x201000, 0x400000, 0x800000, 0x801000, 0xa00000,
                0xc00000, 0xe00000, 0xe01000, 0x1000000, 0x1200000, 0x1201000, 0x40000000, 0x40200000, 0x7fbf200000,
                0x7fc0000000, 0x7fc0001000] do
              line 17 [.ofNat offset, 1, flags, address, pictures, length, use, 1, 1]
                (answer (piece k 1 pictures offset ⟨0, length, use, 1, 1⟩))
  -- What is not the machine's RAM.
  for w in around [0, 1, 1] do
    if let [use, guest, owner] := w then
      line 17 [0x1000, 1, 0, 0, 0, 0x1000, use, guest, owner]
        (answer (piece ⟨0, 0, 0, 0, 0, 0⟩ 1 0 0x1000 ⟨0, 0x1000, use, guest, owner⟩))
