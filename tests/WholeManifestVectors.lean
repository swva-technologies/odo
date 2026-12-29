-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Extent.Spec
import Odo.GuestPlan.Spec
import Odo.Manifest.Spec
import Odo.Socket.Spec
import Odo.Switch.Spec
import tests.WordVectors

/-!
# Whole manifests

A manifest that is well formed, one more for every reason to refuse one, and the
first with each of its words changed.  The build checks that each reason is
given to the manifest made for it.  `main` prints them all with the
specification's answers, for `rust/odo-core-image`, which gives them to the
validator.
-/

open Odo.Spec.Manifest

namespace WholeManifestVectors

/-- The words of a manifest. -/
def encode (m : Manifest) : List UInt64 :=
  let run := fun r : Run => [r.core, r.priority, r.budget, r.period]
  let tables := [
    m.domains.map fun d => [d.label, d.reach],
    m.images.map fun i => [i.item, i.hash0, i.hash1, i.hash2, i.hash3],
    m.programs.map fun p => [p.domain, p.image] ++ run p.run,
    m.machines.map fun k => [k.monitor, k.image, k.initramfs, k.commandLine, k.flags, k.address],
    m.vcpus.map fun v => v.machine :: run v.run,
    m.regions.map fun r => [r.base, r.length, r.use, r.guest, r.owner],
    m.shares.map fun s => [s.region, s.program, s.write],
    m.interrupts.map fun i => [i.number, i.guest, i.owner],
    m.channels.map fun c => [c.source, c.target, c.signal],
    m.desktops.map fun d => [d.screen, d.input],
    m.windows.map fun w =>
      [w.machine, w.pictures, w.name0, w.name1, w.color, w.width, w.height, w.slots, w.hears],
    m.disks.map fun d => [d.server, d.sectors],
    m.extents.map fun e =>
      [e.machine, e.disk, e.first, e.count, e.use, e.access, e.changes]]
  magic :: (tables.map fun t => .ofNat t.length) ++ (tables.flatMap List.flatten)

/-- Half a name, from its characters. -/
def half (characters : String) : UInt64 :=
  characters.foldr (fun c rest => rest * 256 + .ofNat c.toNat) 0

/-- Red's window: two pictures of 64 by 16, a page each, and the keyboard. -/
def red : Window := ⟨0, 19, half "red", 0, 0xff0000, 64, 16, 2, 1⟩

/-- Blue's, whose name has every character it can. -/
def blue : Window := ⟨1, 20, half "blue-wor", half "kstation", 0xff, 32, 32, 2, 0⟩

/-- Red's machine: an initial file system, and every device. -/
def redMachine : Machine := ⟨1, 1, 3, 0, 1492, 0x0100006f6402⟩

/-- Blue's: a command line, a network device and a window.  It is debugged and exposed. -/
def blueMachine : Machine := ⟨2, 2, 0, 1, 11, 0x0200006f6402⟩

/-- Two machines with no flow between them, red (domain 1) and blue (domain 2).
A clock every program may read is below both and a console is above both.  Red
has a disk service of its own, which sees only the pools red shares with it, and red's
disk is two parts of the one that it serves.  Its firmware's variables are on another.  The
console draws the screen and the clock hears the keyboard, for red alone. -/
def base : Manifest where
  domains := [⟨0, 0b1111⟩, ⟨1, 0b1010⟩, ⟨2, 0b1100⟩, ⟨3, 0b1000⟩]
  images := [⟨1, 11, 12, 13, 14⟩, ⟨2, 21, 22, 23, 24⟩, ⟨4, 41, 42, 43, 44⟩]
  programs := [⟨0, 0, ⟨0, 200, 1, 100⟩⟩, ⟨1, 0, ⟨1, 100, 1, 10⟩⟩, ⟨2, 0, ⟨2, 100, 1, 10⟩⟩,
    ⟨3, 0, ⟨0, 50, 1, 100⟩⟩, ⟨1, 0, ⟨1, 120, 1, 20⟩⟩]
  machines := [redMachine, blueMachine]
  vcpus := [⟨0, ⟨1, 90, 2, 10⟩⟩, ⟨0, ⟨3, 90, 10, 10⟩⟩, ⟨1, ⟨2, 90, 1, 3⟩⟩]
  regions := [⟨0x1000, 0x1000, 1, 0, 0⟩,
    -- Red's RAM: the pools of its disk, its network device, its console, its random numbers,
    -- its sockets, its firmware's variables and its window, and the rest.
    ⟨0x200000, 0x800000, 1, 1, 0⟩, ⟨0xa00000, 0x200000, 1, 1, 0⟩,
    ⟨0xc00000, 0x200000, 1, 1, 0⟩, ⟨0xe00000, 0x200000, 1, 1, 0⟩,
    ⟨0x1000000, 0x200000, 1, 1, 0⟩, ⟨0x1200000, 0x200000, 1, 1, 0⟩,
    ⟨0x1400000, 0x400000, 1, 1, 0⟩, ⟨0x1800000, 0x3000, 0, 1, 0⟩,
    -- Blue's, which has a network device and a window.
    ⟨0x2000000, 0x800000, 0, 1, 1⟩, ⟨0x2800000, 0x200000, 1, 1, 1⟩,
    ⟨0x2a00000, 0x400000, 0, 1, 1⟩, ⟨0x2e00000, 0x200000, 0, 1, 1⟩,
    ⟨0x3000000, 0x200000, 0, 1, 1⟩, ⟨0x3200000, 0x200000, 1, 1, 1⟩,
    ⟨0x3400000, 0x1000, 0, 1, 1⟩,
    ⟨0x10000000, 0x1000, 2, 0, 3⟩, ⟨0x10001000, 0x1000, 3, 0, 4⟩,
    ⟨0x10002000, 0x1000, 2, 1, 1⟩, ⟨0x10003000, 0x2000, 1, 0, 1⟩,
    ⟨0x10005000, 0x2000, 1, 0, 2⟩]
  shares := [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨1, 4, 1⟩, ⟨6, 4, 1⟩, ⟨19, 3, 0⟩, ⟨20, 3, 0⟩]
  interrupts := [⟨33, 0, 3⟩, ⟨40, 0, 4⟩, ⟨41, 1, 1⟩]
  channels := [⟨0, 1, 1⟩, ⟨1, 3, 1⟩, ⟨1, 4, 0⟩, ⟨2, 3, 1⟩]
  desktops := [⟨3, 0⟩]
  windows := [red, blue]
  disks := [⟨4, 1000⟩, ⟨4, 8192⟩]
  extents := [⟨0, 0, 500, 100, 0, 0, 0⟩, ⟨0, 1, 100, 2048, 1, 0, 0⟩, ⟨0, 0, 20, 80, 0, 1, 0⟩]

/-- `base`, in which the second machine is of red's domain too, so that frames flow between
the two.  It has sockets, is started again if it ends, has what is between
red's parts of the disk, starts from some of the one that red only reads, and keeps its firmware's
variables beside red's. -/
def kin : Manifest :=
  { base with
    machines := [redMachine, { blueMachine with monitor := 4, flags := 1819 }]
    regions := (((base.regions.set 20 ⟨0x10005000, 0x2000, 1, 0, 4⟩).set 9
      ⟨0x2000000, 0x800000, 1, 1, 1⟩).set 12 ⟨0x2e00000, 0x200000, 1, 1, 1⟩).set 13
      ⟨0x3000000, 0x200000, 1, 1, 1⟩
    extents := base.extents ++
      [⟨1, 0, 100, 400, 0, 0, 0⟩, ⟨1, 1, 3000, 4096, 1, 0, 0⟩, ⟨1, 0, 30, 60, 0, 2, 600⟩] }

/-- `base`, in which blue has a disk too, no window, and one pool for both devices that is not
whole blocks.  Red's disk is nothing to blue, whose monitor serves one itself. -/
def common : Manifest :=
  { base with
    machines := [redMachine, { blueMachine with flags := 59 }]
    regions := ((base.regions.set 9 ⟨0x2000000, 0x7ff000, 1, 1, 1⟩).set 10
      ⟨0x2800000, 0x200000, 0, 1, 1⟩).set 14 ⟨0x3200000, 0x200000, 0, 1, 1⟩
    windows := [red]
    disks := base.disks ++ [⟨2, 5⟩]
    extents := [⟨1, 2, 4, 1, 0, 0, 0⟩] ++ base.extents }

/-- `common`, in which blue has a disk for its firmware's variables too, whose pool is before the
one for its other devices. -/
def keeping : Manifest :=
  { common with
    machines := [redMachine, { blueMachine with flags := 1083 }]
    regions := (common.regions.set 9 ⟨0x2000000, 0x200000, 1, 1, 1⟩).set 10
      ⟨0x2200000, 0x7ff000, 1, 1, 1⟩
    disks := base.disks ++ [⟨2, 2053⟩]
    extents := [⟨1, 2, 5, 2048, 1, 0, 0⟩, ⟨1, 2, 4, 1, 0, 0, 0⟩] ++ base.extents }

/-- `base`, in which the console's program runs blue too, which has sockets.  So red's frames flow to
blue and none back, and neither has a socket to the other. -/
def above : Manifest :=
  { base with
    machines := [redMachine, { blueMachine with monitor := 3, flags := 267 }]
    regions := (base.regions.set 20 ⟨0x10005000, 0x2000, 1, 0, 3⟩).set 12
      ⟨0x2e00000, 0x200000, 1, 1, 1⟩
    shares := base.shares.take 5 }

/-- `kin` with another extent for blue. -/
def bluesPart (e : Extent) : Manifest := { kin with extents := base.extents ++ [e] }

/-- `common` with another region. -/
def commonWith (i : Nat) (r : Region) : Manifest :=
  { common with regions := common.regions.set i r }

/-- `base` with another machine for blue. -/
def bluer (k : Machine) : Manifest := { base with machines := base.machines.set 1 k }

/-- `base` with other regions. -/
def placed (changes : List (Nat × Region)) : Manifest :=
  { base with regions := changes.foldl (fun all (i, r) => all.set i r) base.regions }

/-- `base` with another window for red. -/
def redder (w : Window) : Manifest := { base with windows := base.windows.set 0 w }

/-- For each refusal, `base` with one relation broken. -/
def refused : List (Refusal × Manifest) := [
  -- A table too long.
  (.layout, { base with domains := .replicate 33 ⟨0, 0⟩ }),
  -- A fifth label.
  (.label, { base with domains := base.domains.set 3 ⟨4, 0b1000⟩ }),
  -- Red says that it may tell blue.
  (.forbiddenFlow, { base with domains := base.domains.set 1 ⟨1, 0b1110⟩ }),
  -- The console's domain may learn from red, and red does not say so.
  (.undeclaredFlow, { base with domains := base.domains.set 1 ⟨1, 0b0010⟩ }),
  -- One item, two images.
  (.imageItem, { base with images := base.images.set 1 ⟨1, 21, 22, 23, 24⟩ }),
  -- A flow to a fifth domain.
  (.noSuchDomain, { base with domains := base.domains.set 3 ⟨3, 0b11000⟩ }),
  -- A program of a fifth domain.
  (.noSuchDomain, { base with programs := base.programs.set 3 ⟨4, 0, ⟨0, 50, 1, 100⟩⟩ }),
  (.noSuchImage, bluer { blueMachine with image := 3 }),
  (.noSuchImage, bluer { blueMachine with initramfs := 4 }),
  (.noSuchImage, bluer { blueMachine with commandLine := 4 }),
  (.noSuchProgram, { base with interrupts := base.interrupts.set 0 ⟨33, 0, 5⟩ }),
  (.noSuchMachine, { base with vcpus := base.vcpus.set 2 ⟨2, ⟨2, 90, 1, 3⟩⟩ }),
  (.noSuchRegion, { base with shares := base.shares.set 5 ⟨21, 3, 0⟩ }),
  -- A fifth core.
  (.placement, { base with vcpus := base.vcpus.set 2 ⟨1, ⟨4, 90, 1, 3⟩⟩ }),
  -- A budget longer than its period.
  (.budget, { base with vcpus := base.vcpus.set 2 ⟨1, ⟨2, 90, 4, 3⟩⟩ }),
  -- All of a core on which a program has a tenth.
  (.overcommitted, { base with vcpus := base.vcpus.set 2 ⟨1, ⟨2, 90, 3, 3⟩⟩ }),
  -- Red's monitor for both machines.
  (.monitorShared, bluer { blueMachine with monitor := 1 }),
  -- A twelfth flag.
  (.field, bluer { blueMachine with flags := 2048 }),
  -- Half a page.
  (.regionShape, { base with regions := base.regions.set 15 ⟨0x3400000, 0x800, 0, 1, 1⟩ }),
  -- Red's pool runs into the next.
  (.regionOverlap, { base with regions := base.regions.set 1 ⟨0x201000, 0x800000, 1, 1, 0⟩ }),
  -- The device that masters the bus, given to blue.
  (.busMaster, { base with regions := base.regions.set 18 ⟨0x10002000, 0x1000, 3, 1, 1⟩ }),
  (.repeated, { base with shares := base.shares.set 1 ⟨0, 1, 0⟩ }),
  -- Red's private memory, shown to its disk service.
  (.notShareable, { base with shares := base.shares.set 2 ⟨8, 4, 1⟩ }),
  -- A device's registers, shared.
  (.notShareable, { base with shares := base.shares.set 2 ⟨17, 1, 0⟩ }),
  -- Red's pool, shown to blue's monitor.
  (.shareAgainstFlow, { base with shares := base.shares.set 2 ⟨1, 2, 0⟩ }),
  -- Red writes what every program reads.
  (.shareAgainstFlow, { base with shares := base.shares.set 0 ⟨0, 1, 1⟩ }),
  -- A core's own timer.
  (.interruptNumber, { base with interrupts := base.interrupts.set 0 ⟨27, 0, 3⟩ }),
  (.interruptShared, { base with interrupts := base.interrupts.set 2 ⟨40, 1, 1⟩ }),
  (.channelToItself, { base with channels := base.channels.set 2 ⟨1, 1, 0⟩ }),
  -- Red signals blue.
  (.channelAgainstFlow, { base with channels := base.channels.set 1 ⟨1, 2, 1⟩ }),
  -- Red calls the console, whose answer would come back.
  (.channelAgainstFlow, { base with channels := base.channels.set 1 ⟨1, 3, 0⟩ }),
  -- The console sees every picture and hears every key.
  (.oneService, { base with desktops := [⟨3, 3⟩] }),
  (.noSuchProgram, { base with desktops := [⟨5, 0⟩] }),
  (.noDesktop, { base with desktops := [] }),
  -- Two screens.
  (.layout, { base with desktops := [⟨3, 0⟩, ⟨3, 0⟩] }),
  -- No name, a space, and a character after the end.
  (.windowName, redder { red with name0 := 0 }),
  (.windowName, redder { red with name0 := half "red " }),
  (.windowName, redder { red with name1 := half "x" }),
  -- Red's monitor is to draw the screen, blue's window on it.
  (.windowAgainstFlow, { base with desktops := [⟨1, 0⟩] }),
  -- The console hears the keyboard and may not tell red.
  (.windowAgainstFlow, { base with desktops := [⟨4, 3⟩], windows := [red] }),
  -- Red's private memory, then the pool red itself holds, then blue's pictures.
  (.pictureRegion, redder { red with pictures := 8 }),
  (.pictureRegion, redder { red with pictures := 7 }),
  (.pictureRegion, redder { red with pictures := 20 }),
  (.noSuchRegion, redder { red with pictures := 21 }),
  (.windowSize, redder { red with height := 0 }),
  (.windowSize, redder { red with slots := 17 }),
  -- A third slot, then a line that starts a second page.
  (.pictureRoom, redder { red with slots := 3 }),
  (.pictureRoom, redder { red with height := 17 }),
  -- Two windows for blue.
  (.repeated, redder { red with machine := 1, pictures := 20 }),
  -- A color of more than three bytes, and a machine that hears twice.
  (.field, redder { red with color := 0x1ff0000 }),
  (.field, redder { red with hears := 2 }),
  (.noSuchMachine, { base with windows := [red, { blue with machine := 2 }] }),
  -- Blue's window under red's name and color.
  (.windowsAlike, redder { red with name0 := blue.name0, name1 := blue.name1,
                                    color := blue.color }),
  -- Two machines of one domain, one region for both pictures.
  (.windowsAlike, { kin with windows := [red, { blue with pictures := 19 }] }),
  -- Everybody's address, and one of seven bytes.
  (.address, bluer { blueMachine with address := 0xffffffffffff }),
  (.address, bluer { blueMachine with address := 0x1000000000000 }),
  (.addressShared, bluer { blueMachine with address := redMachine.address }),
  -- None for blue, and five for red.
  (.processors, { base with vcpus := base.vcpus.take 2 }),
  (.processors, { base with vcpus := .replicate 5 ⟨0, ⟨2, 90, 1, 100⟩⟩ ++ [⟨1, ⟨2, 90, 1, 3⟩⟩] }),
  -- Red's disk is taken away, and its pool stays.
  (.pool, { base with machines := base.machines.set 0 { redMachine with flags := 1476 } }),
  -- So with the disk for its variables.
  (.pool, { base with machines := base.machines.set 0 { redMachine with flags := 468 } }),
  -- The disk's pool a page short, and the next one there a page early.
  (.pool, placed [(1, ⟨0x200000, 0x7ff000, 1, 1, 0⟩)]),
  -- Half a block for the window, and one block for pictures that need two.
  (.pool, placed [(14, ⟨0x3200000, 0x100000, 1, 1, 1⟩)]),
  (.pool, placed [(20, ⟨0x10005000, 0x400000, 1, 0, 2⟩)]),
  -- More of blue may be shared than its pools.
  (.pool, placed [(15, ⟨0x3400000, 0x1000, 1, 1, 1⟩)]),
  -- The common pool a page longer than it may be, all else red's, then a second one, then a
  -- window beside it, then no device for it.
  (.pool, { common with
    regions := common.regions.map (fun r =>
      if r.guest = 1 ∧ r.use < 2 ∧ r.owner = 1 then { r with use := 0, owner := 0 } else r) ++
        [⟨0x40000000, 0x40001000, 1, 1, 1⟩] }),
  (.pool, commonWith 10 ⟨0x2800000, 0x200000, 1, 1, 1⟩),
  (.pool, { common with windows := base.windows }),
  (.pool, { common with
    machines := [redMachine, { blueMachine with flags := 43, address := 0 }] }),
  -- Private memory where the common pool should be.
  (.poolMissing, commonWith 9 ⟨0x2000000, 0x7ff000, 0, 1, 1⟩),
  -- Private memory where a pool should be: red's window's, and those of a disk, a console,
  -- random numbers and sockets for blue.
  (.poolMissing, placed [(7, ⟨0x1400000, 0x400000, 0, 1, 0⟩)]),
  (.poolMissing, bluer { blueMachine with flags := 27 }),
  (.poolMissing, bluer { blueMachine with flags := 75 }),
  (.poolMissing, bluer { blueMachine with flags := 139 }),
  (.poolMissing, bluer { blueMachine with flags := 267 }),
  -- And for blue's variables, with pools of its own and with a common one.
  (.poolMissing, bluer { blueMachine with flags := 1035 }),
  (.poolMissing, { keeping with regions := keeping.regions.set 9 ⟨0x2000000, 0x200000, 0, 1, 1⟩ }),
  -- All of blue's RAM is red's, then all but where a disk's pool would be, then too much.
  (.ramSize, placed [(9, ⟨0x2000000, 0x800000, 0, 1, 0⟩),
    (10, ⟨0x2800000, 0x200000, 0, 1, 0⟩),
    (11, ⟨0x2a00000, 0x400000, 0, 1, 0⟩),
    (12, ⟨0x2e00000, 0x200000, 0, 1, 0⟩),
    (13, ⟨0x3000000, 0x200000, 0, 1, 0⟩),
    (14, ⟨0x3200000, 0x200000, 0, 1, 0⟩),
    (15, ⟨0x3400000, 0x1000, 0, 1, 0⟩)]),
  (.ramSize, placed [(10, ⟨0x2800000, 0x200000, 0, 1, 0⟩),
    (11, ⟨0x2a00000, 0x400000, 0, 1, 0⟩),
    (12, ⟨0x2e00000, 0x200000, 0, 1, 0⟩),
    (13, ⟨0x3000000, 0x200000, 0, 1, 0⟩),
    (14, ⟨0x3200000, 0x200000, 0, 1, 0⟩),
    (15, ⟨0x3400000, 0x1000, 0, 1, 0⟩)]),
  (.ramSize, { base with
    regions := base.regions ++ [⟨0x8000000000, 0x7fc0000000, 0, 1, 1⟩] }),
  (.noSuchProgram, { base with disks := [⟨5, 1000⟩] }),
  (.diskSize, { base with disks := [⟨4, 0⟩] }),
  (.diskSize, { base with disks := [⟨4, 0x40000000000001⟩] }),
  (.noSuchMachine, bluesPart ⟨2, 0, 100, 400, 0, 0, 0⟩),
  (.noSuchDisk, bluesPart ⟨1, 2, 100, 400, 0, 0, 0⟩),
  -- No sector, one past the end, and an end past the last word.
  (.extentRange, bluesPart ⟨1, 0, 100, 0, 0, 0, 0⟩),
  (.extentRange, bluesPart ⟨1, 0, 601, 400, 0, 0, 0⟩),
  (.extentRange, bluesPart ⟨1, 0, 0xffffffffffffffff, 2, 0, 0, 0⟩),
  (.extentRange, bluesPart ⟨1, 0, 20, 80, 0, 2, 921⟩),
  -- Blue is given what is free of the disk that red's service sees, then red's service is
  -- the console, which red may write to and not hear.
  (.diskAgainstFlow, { common with extents := base.extents ++ [⟨1, 0, 0, 10, 0, 0, 0⟩] }),
  (.diskAgainstFlow, { base with disks := base.disks.set 0 ⟨3, 1000⟩ }),
  -- Red's second part is on another disk, and so is a second one of its variables.
  (.twoDisks, { base with extents := base.extents.set 2 ⟨0, 1, 20, 80, 0, 0, 0⟩ }),
  (.twoDisks, { base with
    disks := base.disks ++ [⟨4, 9999⟩], extents := base.extents ++ [⟨0, 2, 20, 2048, 1, 0, 0⟩] }),
  -- A part for something else, one that is used in no way that there is, one that is only
  -- read and says where its changes go, and one sector too few for variables.
  (.field, { base with extents := base.extents.set 0 ⟨0, 0, 500, 100, 2, 0, 0⟩ }),
  (.field, bluesPart ⟨1, 0, 100, 400, 0, 3, 0⟩),
  (.field, bluesPart ⟨1, 0, 100, 400, 0, 1, 600⟩),
  (.variablesSize, { base with extents := base.extents.set 1 ⟨0, 1, 100, 2047, 1, 0, 0⟩ }),
  -- Blue has the last sector of one of red's parts, then the first, then all, and then red has
  -- one sector twice.
  (.sectorsShared, bluesPart ⟨1, 0, 99, 400, 0, 0, 0⟩),
  (.sectorsShared, bluesPart ⟨1, 0, 101, 400, 0, 0, 0⟩),
  (.sectorsShared, bluesPart ⟨1, 0, 0, 1000, 0, 0, 0⟩),
  -- Blue only reads what red may write, and writes what red only reads.
  (.sectorsShared, bluesPart ⟨1, 0, 599, 1, 0, 1, 0⟩),
  (.sectorsShared, bluesPart ⟨1, 0, 20, 80, 0, 0, 0⟩),
  -- What blue changes goes to what red writes, to what red reads, and to what it changes itself.
  (.sectorsShared, bluesPart ⟨1, 0, 20, 80, 0, 2, 599⟩),
  (.sectorsShared, bluesPart ⟨1, 0, 600, 80, 0, 2, 99⟩),
  (.sectorsShared, bluesPart ⟨1, 0, 700, 80, 0, 2, 779⟩),
  (.sectorsShared, { base with extents := base.extents.set 2 ⟨0, 0, 21, 480, 0, 1, 0⟩ }),
  -- Red's variables are where its own disk is.
  (.sectorsShared, { base with
    extents := [⟨0, 1, 100, 2048, 0, 0, 0⟩, ⟨0, 1, 2147, 2048, 1, 0, 0⟩] }),
  -- A disk of nothing, and parts for a machine that has no disk.
  (.diskMissing, { base with extents := [] }),
  -- No place for red's variables.
  (.diskMissing, { base with extents := [⟨0, 0, 500, 100, 0, 0, 0⟩] }),
  (.diskMissing, { base with
    machines := [redMachine, { blueMachine with monitor := 4 }]
    regions := base.regions.set 20 ⟨0x10005000, 0x2000, 1, 0, 4⟩
    extents := base.extents ++ [⟨1, 0, 100, 400, 0, 0, 0⟩] }),
  (.diskMissing, { base with
    machines := [redMachine, { blueMachine with monitor := 4 }]
    regions := base.regions.set 20 ⟨0x10005000, 0x2000, 1, 0, 4⟩
    extents := base.extents ++ [⟨1, 1, 3000, 4096, 1, 0, 0⟩] })]

/-- The refusal, if the words are refused. -/
def refusal? (words : List UInt64) : Option Refusal :=
  match read words with
  | .ok _ => none
  | .error r => some r

-- The words of `base` are read back as `base`.
#guard (read (encode base)).toOption = some base
#guard (read (encode kin)).toOption = some kin
#guard (read (encode common)).toOption = some common
#guard (read (encode above)).toOption = some above
#guard (read (encode keeping)).toOption = some keeping
-- Each manifest is refused for the reason it was made for.
#guard refused.all fun (r, m) => refusal? (encode m) = some r
-- There is one for every reason.
#guard (List.range 47).all fun i => refused.any fun (r, _) => r.code = i + 1

/-- Prints a manifest: its refusal by name and by code, or `ok 0`, then its
words. -/
def whole (words : List UInt64) : IO Unit :=
  let (name, code) := match refusal? words with
    | none => ("ok", 0)
    | some r => (((reprStr r).splitOn ".").getLast!, r.code)
  IO.println (" ".intercalate ([name, toString code] ++ words.map toString))

/-- A yes or a no. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- An image that may not be there: whether it is, and its words. -/
def optional : Option Image → List Nat
  | none => .replicate 6 0
  | some i => [1, i.item.toNat, i.hash0.toNat, i.hash1.toNat, i.hash2.toNat, i.hash3.toNat]

/-- The words of a disk with at most two extents: how many there are, the disk that they are of,
and each one's words that say which sectors it has and what may be done there. -/
def parts (m : Manifest) (i : Nat) (use : UInt64) : List Nat :=
  let extents := m.extentsOf i use
  let disk := (extents.head?.map (·.disk.toNat)).getD 0
  [extents.length, disk] ++ (extents.flatMap (fun e =>
    [e.first.toNat, e.count.toNat, e.access.toNat, e.changes.toNat]) ++ .replicate 8 0).take 8

/-- Prints what manifest `number` says of its machine `i`: its plan, the ports that its
frames may flow to if every machine has a network device, the machines that its sockets reach,
its disk and the one for its firmware's variables. -/
def planned (number : Nat) (m : Manifest) (i : Nat) : IO Unit := do
  let some p := Odo.Spec.GuestPlan.plan m i | throw (.userError "no plan")
  let switch := Odo.Spec.Switch.ofManifest m
  let flows := ((List.range m.machines.length).filter (switch.flows i)).foldl (· + 2 ^ ·) 0
  let peers := ((List.range m.machines.length).filter (Odo.Spec.Socket.reachOf m i)).foldl (· + 2 ^ ·) 0
  let words := [number, i] ++ optional (some p.kernel) ++ optional p.initramfs ++
    optional p.commandLine ++ [p.processors, p.ramSize, bit p.console, bit p.ends, bit p.disk,
      bit p.terminal, bit p.entropy, bit p.sockets, bit p.restarts, p.address.toNat, p.window, bit p.hears, p.common,
      bit p.variables, flows, peers] ++ parts m i 0 ++ parts m i 1
  IO.println (" ".intercalate (words.map toString))

end WholeManifestVectors

open WholeManifestVectors in
/-- Entry point.  After the whole manifests come the plans of the machines of the first five,
and then changes to the first: a code, the number of words that are left, a word's position
and its new value. -/
def main : IO Unit := do
  let words := encode base
  whole words
  whole (encode kin)
  whole (encode common)
  whole (encode above)
  whole (encode keeping)
  for (_, m) in refused do whole (encode m)
  IO.println "plans"
  for (number, m) in [(0, base), (1, kin), (2, common), (3, above), (4, keeping)] do
    for i in [0, 1] do planned number m i
  IO.println "changes"
  let change := fun (length i : Nat) (value : UInt64) =>
    let changed := (words ++ [0, 0]).set i value |>.take length
    IO.println s!"{((refusal? changed).map Refusal.code).getD 0} {length} {i} {value}"
  for length in List.range (words.length + 3) do change length 0 magic
  for i in List.range words.length do
    let w := words.getD i 0
    for value in WordVectors.edges ++ [w - 1, w + 1, w ^^^ 4, w ^^^ 8, w ^^^ 64, w ^^^ 128, w ^^^ 256, 32, 64, 128,
        256, 512, 1024, 2048, 4096, w ^^^ 0x100000000] do
      change words.length i value
