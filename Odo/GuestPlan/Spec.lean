-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Spec

/-!
# A guest's plan: specification

What the manifest says about one machine, put together for whoever starts it: the images it
starts from with their hashes, its processors, its RAM and its devices.  `Plan.board` is the
board that the guest finds, so that who puts the images in RAM and who answers the guest's
exits work from one description.

A plan has two things that no row of the manifest says: the size of the window's pool and that of
the pool that a machine's devices have in common, if there is one.  Each is the length of the
region that begins where `Odo.Spec.Board` puts that pool.
-/

namespace Odo.Spec.GuestPlan

open Odo.Spec.Manifest

/-- What a machine is started from and what its guest is to find. -/
structure Plan where
  /-- The kernel. -/
  kernel : Image
  /-- The initial file system, if it has one. -/
  initramfs : Option Image
  /-- The kernel's command line, if it has one. -/
  commandLine : Option Image
  /-- How many virtual CPUs it has. -/
  processors : Nat
  /-- The size of its RAM in bytes. -/
  ramSize : Nat
  /-- Whether it has the development console. -/
  console : Bool
  /-- Whether it ends when it accesses an address where nothing is. -/
  ends : Bool
  /-- Whether it has a disk. -/
  disk : Bool
  /-- Whether it has a console that it is typed to at. -/
  terminal : Bool
  /-- Whether it has a source of random numbers. -/
  entropy : Bool
  /-- Whether it has sockets to other machines. -/
  sockets : Bool
  /-- Whether it is started again when it ends by itself, unless it switched itself off. -/
  restarts : Bool
  /-- The address of its network device, or 0 if it has none. -/
  address : UInt64
  /-- The size of its window's pool in bytes, or 0 if it has no window. -/
  window : Nat
  /-- Whether it hears the keyboard and the pointer. -/
  hears : Bool
  /-- The size of the pool that its devices have in common in bytes, or 0 if each has its own. -/
  common : Nat
  /-- Whether it has a disk for its firmware's variables. -/
  variables : Bool
  deriving DecidableEq, Repr

/-- The image that a machine's field names, from 1 on.  0 names none. -/
def named (m : Manifest) (w : UInt64) : Option Image :=
  if w = 0 then none else m.images[w.toNat - 1]?

/-- The length of the shareable region that begins `place` bytes from where RAM does, if the
first of these regions begins at `offset`; 0 if there is none. -/
def poolAt (place : Nat) : Nat → List Region → Nat
  | _, [] => 0
  | offset, r :: rest =>
    if offset = place ∧ r.use = 1 then r.length.toNat
    else poolAt place (offset + r.length.toNat) rest

/-- The size of the pool of machine `i`'s window. -/
def windowPool (m : Manifest) (i : Nat) : Nat :=
  if m.picturesOf i = 0 then 0
  else poolAt Board.windowPlace 0 (m.ramOf i)

/-- The size of the pool that the devices of `k`, which is machine `i`, have in common. -/
def commonPool (m : Manifest) (i : Nat) (k : Machine) : Nat :=
  if k.common then poolAt k.commonPlace 0 (m.ramOf i) else 0

/-- The plan of machine `i`. -/
def plan (m : Manifest) (i : Nat) : Option Plan :=
  match m.machines[i]? with
  | none => none
  | some k => (m.images[k.image.toNat]?).map fun kernel => {
      kernel
      initramfs := named m k.initramfs
      commandLine := named m k.commandLine
      processors := m.processorsOf i
      ramSize := lengthOf (m.ramOf i)
      console := k.console
      ends := k.ends
      disk := k.disk
      terminal := k.terminal
      entropy := k.entropy
      sockets := k.sockets
      restarts := k.restarts
      address := k.address
      window := windowPool m i
      hears := m.windows.any fun w => w.machine.toNat == i && w.hears == 1
      common := commonPool m i k
      variables := k.variables }

/-- The board of a guest with this plan, whose initial file system is in RAM from `start` up to
`stop`, and whose command line is `line`. -/
def Plan.board (p : Plan) (start stop : UInt64) (line : List UInt8) : Board.Guest where
  processors := p.processors
  ramSize := .ofNat p.ramSize
  initramfsStart := start
  initramfsEnd := stop
  commandLine := line
  console := p.console
  disk := p.disk
  network := p.address != 0
  terminal := p.terminal
  entropy := p.entropy
  socket := p.sockets
  window := .ofNat p.window
  hears := p.hears
  common := .ofNat p.common
  variables := p.variables

end Odo.Spec.GuestPlan
