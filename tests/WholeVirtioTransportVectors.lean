-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioTransport.Spec

/-!
# Whole virtio transport vectors

Prints runs of a driver's writes and a device's events and what the specification then
answers, for `rust/odo-core-image`.  This file does not import the core.  A device has
three queues.  A line is decimal numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new device: RAM's base and size, then its kind, vendor, features and queue limits, and 0, or 1 with its pool's base and size |
| 1 | a write's offset, width and value; 0, 1 (reset), 2 (start), 3 and the queue notified, 4 (reset, let go), 5 and the queue to let go of, or 6 (wait) |
| 2 | a read: the offset, the width and the value |
| 3 | an event: 0 a buffer used, 1 the configuration changed, 2 the device is broken, 3 it let go of every queue, 4 and the queue that it let go of |
| 4 | the interrupt line, the features taken, and for each queue 0, or 1 with its size and areas |
-/

open Odo.Spec.Decode Odo.Spec.MemoryMap Odo.Spec.VirtioTransport

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- The offsets of the registers. -/
def registers : List Nat :=
  [0, 4, 8, 0xc, 0x10, 0x14, 0x34, 0x44, 0x60, 0x70, 0x80, 0xb0, 0xb4, 0xb8, 0xbc, 0xfc, 0x100]

/-- All that a device answers. -/
def answers (d : Device) (s : State) : IO Unit := do
  for offset in registers do say [2, offset, 4, read d s offset .word]
  say [2, 4, 2, read d s 4 .half]
  say ([4, s.line.toNat, s.taken] ++ s.queues.flatMap fun q =>
    if q.ready then [1, q.size, q.descriptors, q.available, q.used] else [0])

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  let base := 0x40000000
  -- The last device's memory ends at the last page of the address space.
  for (base, size, d, pool) in ([
      (base, 0x10000, ⟨2, 0x6f646f, 2 ^ 32 + 0x25, 1, [256, 256, 256]⟩, none),
      (base, 0x3000, ⟨1, 0xffffffff, 0xffffffffffffffff, 2 ^ 63 + 1, [8, 0, 0xffffffff]⟩, none),
      (0xfffffffffffe0000, 0x1f000, ⟨4, 0, 2 ^ 32, 0, [0x8000, 1, 64]⟩, none),
      -- A device confined to a pool in the middle of RAM.
      (base, 0x20000, ⟨2, 0x6f646f, 2 ^ 32 + 0x200, 0, [256, 64, 8]⟩, some (base + 0x8000, 0x4000))] :
      List (Nat × Nat × Device × Option (Nat × Nat))) do
    say ([0, base, size, d.id, d.vendor, d.offered, d.required] ++ d.limits ++
      match pool with
        | some (base, size) => [1, base, size]
        | none => [0])
    let map := reach [⟨⟨⟨.ofNat base⟩, .ofNat size⟩, .ram⟩]
      (pool.map fun (base, size) => ⟨⟨.ofNat base⟩, .ofNat size⟩)
    let d := if pool.isSome then d.confined else d
    let mut s := State.reset d 0
    answers d s
    -- The writes that take features or that describe and enable a queue.  The driver
    -- sometimes gets one wrong.
    let mut planned : List (Nat × Nat) := []
    for i in List.range 6000 do
      let mut drawn : List Nat := []
      for _ in List.range 3 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, c] := drawn | continue
      if a % 16 = 0 then
        -- The device acts.  It breaks seldom, for only a reset mends it.
        let kind := if b % 64 = 0 then 2 else if s.releasing && c % 2 = 0 then 3
          else if s.phase = .live && c % 4 = 0 then 4 else b % 2
        s := match kind with
          | 0 => s.usedBuffer
          | 1 => s.configurationChanged
          | 2 => s.broken
          | 3 => s.released
          | _ => s.stopped (b / 64 % 4)
        say ([3, kind] ++ if kind = 4 then [b / 64 % 4] else [])
      else
        let next := (s.phase.next.getD .live).bits
        let address := base + b % (size + 0x400) / 4 * 4
        if s.phase = .driver && planned.isEmpty && b % 3 = 0 then
          planned := [(0x24, 0), (0x20, d.required % 2 ^ 32), (0x24, 1),
            (0x20, (d.required / 2 ^ 32) ||| 1), (0x70, 11)]
        if s.phase = .agreed && planned.isEmpty && b % 3 = 0 then
          -- One of the areas ends where memory does, or up to 16 bytes from there.
          let n := 2 ^ (c % 9)
          -- Seldom, a confined device's driver does not keep to the pool.
          let (base, size) := if a / 64 % 8 = 0 then (base, size) else pool.getD (base, size)
          let last := fun which align length =>
            if c / 16 % 4 = which then (base + size - length + a / 512 % 32 - 8) / align * align
            else base + b / 8 % 0x2000 / align * align
          let (table, available, used) :=
            (last 0 16 (16 * n), last 1 2 (6 + 2 * n), last 2 4 (6 + 8 * n))
          planned := [(0x30, b / 3 % 3), (0x38, n), (0x80, table % 2 ^ 32), (0x84, table / 2 ^ 32),
            (0x90, available % 2 ^ 32), (0x94, available / 2 ^ 32), (0xa0, used % 2 ^ 32),
            (0xa4, used / 2 ^ 32), (0x44, 1)]
        -- What a driver does of its own accord.
        let chosen := match a / 16 % 32 with
          | 0 | 1 | 2 | 3 => (0x70, if (s.failed || s.needsReset) && b % 2 = 0 then 0 else next)
          | 4 => (0x70, if c % 8 < 2 then 0 else if c % 8 = 4 then s.phase.bits + 128 else c % 256)
          | 5 | 6 => (0x24, if c % 8 = 0 then c else c % 2)
          | 7 | 8 | 9 => (0x20, if s.takenSelect = 1 then (d.required / 2 ^ 32) ||| 1
              else if c % 4 = 0 then c else d.required % 2 ^ 32)
          | 10 | 11 => (0x30, if c % 16 = 0 then c else c % 3)
          | 12 | 13 => (0x38, if c % 4 = 0 then c % 300 else 2 ^ (c / 4 % 9))
          | 14 | 15 | 16 => (0x44, if c % 8 = 0 then c else c % 2)
          | 17 | 18 | 19 | 20 | 21 => (0x50, if c % 16 = 0 then c else c % 3)
          | 22 | 23 => (0x64, c % 4)
          | 24 => (0x80 + c % 6 * 8, address % 2 ^ 32)
          | 25 => (0x84 + c % 5 * 8, base / 2 ^ 32)
          | 26 => (0x14, c % 3)
          | 27 => (c % 64 * 4, b)
          | _ => (c % 0x120, b)
        let (register, value) := match planned with
          | write :: _ => if a / 16 % 32 < 29 then write else chosen
          | [] => chosen
        planned := planned.tail
        -- Seldom, a width that no register takes.
        let width : Width := if c % 61 = 0 then .half else if c % 61 = 1 then .double else .word
        let high := if width = .double then a * 2 ^ 32 else 0
        let (after, effect) := write map d s register width (value + high)
        s := after
        say ([1, register, width.bytes, value + high] ++ match effect with
          | .none => [0]
          | .reset => [1]
          | .start => [2]
          | .notify queue => [3, queue]
          | .release => [4]
          | .wait => [6]
          | .stop queue => [5, queue])
      if i % 16 = 0 then answers d s
    answers d s
