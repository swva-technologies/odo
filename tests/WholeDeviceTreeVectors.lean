-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Board.Spec

/-!
# Whole device tree vectors

Prints guests, and the device tree the specification gives each, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal
numbers: how many processors; the RAM's size; the addresses where the initial
file system begins and ends; 1 if it has the development console and 0 if not, and the same for a
disk, a network device, a console, random
numbers and sockets; the size of its window's pool; 1 if it hears the keyboard and 0 if not;
the size of its common pool; 1 if it has a disk for variables and 0 if not; the length of the command line and its bytes; then 0 if there is no
such guest, or 1, the number of 32-bit words in the tree and those words.
-/

open Odo.Spec.Board

/-- Prints a guest and its tree. -/
def say (g : Guest) : IO Unit :=
  let answer := if g.Valid then
      let words := Odo.Spec.DeviceTree.write (reservations g) names (tree g)
      1 :: words.length :: words.map UInt32.toNat
    else [0]
  IO.println (" ".intercalate ((g.processors :: g.ramSize.toNat :: g.initramfsStart.toNat ::
    g.initramfsEnd.toNat :: g.console.toNat :: g.disk.toNat :: g.network.toNat ::
    g.terminal.toNat :: g.entropy.toNat :: g.socket.toNat :: g.window.toNat :: g.hears.toNat ::
    g.common.toNat :: g.variables.toNat :: g.commandLine.length ::
    g.commandLine.map UInt8.toNat ++ answer).map toString))

/-- A command line of `n` bytes, none of them zero. -/
def line (n : Nat) : List UInt8 := (List.range n).map fun i => .ofNat (1 + i * 37 % 255)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let g : Guest := ⟨2, 0x10000000, 0x42200000, 0x42323456, text "console=hvc0 root=/dev/vda",
    true, true, true, true, true, true, 0x1000000, true, 0, true⟩
  for processors in List.range 10 do
    for n in List.range 10 do
      say { g with
        processors := processors, commandLine := line n, console := n % 3 = 0, disk := n % 2 = 0,
        network := n % 5 < 2, terminal := n % 7 < 3, entropy := n % 4 < 2,
        socket := n % 3 < 2, window := .ofNat (n / 4 * 0x400000), hears := n == 9,
        variables := n % 5 = 1 }
  for n in [100, 2045, 2046, 2047, 2048] do
    say { g with processors := 8, commandLine := line n }
  -- Every choice of devices.
  for n in List.range 384 do
    say { g with
      console := n % 2 = 0, disk := n / 2 % 2 = 0, network := n / 4 % 2 = 0,
      terminal := n / 8 % 2 = 0, entropy := n / 16 % 2 = 0,
      socket := n / 32 % 2 = 0
      window := if n % 192 < 64 then 0 else 0x1000000, hears := n % 192 < 128 && 64 ≤ n % 192
      variables := n < 192 }
  -- A zero anywhere in the command line.
  for i in List.range g.commandLine.length do
    say { g with commandLine := g.commandLine.set i 0 }
  for ram in [0, 0xfff, 0x1000, 0x10000001, 0x2323000, 0x2324000, 0x7fbffff000, 0x7fc0000000,
      0x7fc0001000, 0xfffffffffffff000] do
    say { g with ramSize := ram }
  for (start, stop) in [(0x40000000, 0x40000000), (0x3fffffff, 0x40000000), (0, 0),
      (0x40000000, 0x50000000), (0x50000000, 0x50000000), (0x4fffffff, 0x50000001),
      (0x42200001, 0x42200000), (0x42200000, 0xffffffffffffffff), (0x41200000, 0x41200000),
      (0x411fffff, 0x41200000), (0x421fffff, 0x42200000), (0x42200000, 0x42200000)] do
    for only in List.range 7 do
      for window in [0, 0x1000000] do
        say { g with
          initramfsStart := start, initramfsEnd := stop, disk := only = 1,
          network := only = 2, terminal := only = 3, entropy := only = 4, socket := only = 5
          variables := only = 6, window := window, hears := false }
  -- A window's pool of every kind of size, and a guest that hears without a window.
  for window in [0, 1, 0x1000, 0x100000, 0x200000, 0x300000, 0x3fe00000, 0x40000000, 0x40200000,
      0x100000000, 0xffffffffffe00000] do
    for hears in [false, true] do
      say { g with
        ramSize := 0x7fc0000000, initramfsStart := 0x90000000,
        initramfsEnd := 0x90000001, window := window, hears := hears }
  -- A common pool of every kind of size, for every choice of devices, up to the initial file
  -- system and beyond.
  for common in [1, 0xfff, 0x1000, 0x1001, 0x2300000, 0x2400000, 0x3fffffff, 0x40000000, 0x40001000,
      0x100000000, 0x100001000, 0xfffffffffffff000] do
    for n in List.range 128 do
      say { g with
        ramSize := 0x7fc0000000, initramfsStart := 0x80000000, initramfsEnd := 0x80000001,
        disk := n % 2 = 0, network := n / 2 % 2 = 0, terminal := n / 16 % 2 = 0,
        entropy := n / 32 % 2 = 0, socket := n / 64 % 2 = 0,
        window := if n / 4 % 2 = 0 then 0 else 0x200000, hears := false,
        console := n / 8 % 2 = 0, common := common, variables := n / 3 % 2 = 0 }
  for common in [0x1fff000, 0x2000000, 0x2001000, 0x2200000, 0x2201000] do
    for variables in [false, true] do
      say { g with window := 0, hears := false, common := common, variables := variables }
