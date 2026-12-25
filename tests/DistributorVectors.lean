-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Distributor
import tests.WordVectors

/-!
# Interrupt distributor vectors

Prints inputs of the core's eight functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`register`, 1 is `write`, 2 is `read`, 3 is `pending`, 4 is `recipients`, 5 is
`put`, 6 is `risen` and 7 is `type`, each with its words in the core's order.

A bank is described in `Odo/Core/Distributor.lean`.  Here `holding` makes the
specification's distributor from one, and `wordOf` reads a word of one back.
-/

open Odo.Spec Odo.Spec.Decode Odo.Spec.Distributor WordVectors

/-- A distributor whose every bank has these words. -/
def holding (processors : Nat) (word : Nat → UInt64) : Distributor where
  processors := processors
  lines := 1024
  enabled := false
  irq := fun _ n =>
    let bit := fun w => Lanes.lane 1 (word w).toNat (n % 32) == 1
    let byte := fun w => Lanes.lane 8 (word (w + n % 32 / 8)).toNat (n % 8)
    { enabled := bit 0, latch := bit 1, line := bit 2, active := bit 3, edge := bit 4
      priority := byte 5
      targets := if n < 32 then 0 else byte 9
      sources := if n < 16 then byte 9 else 0 }

/-- Word `w` of the bank that holds `cpu`'s copy of a block. -/
def wordOf (d : Distributor) (cpu block w : Nat) : UInt64 :=
  let irq := fun k => d.get cpu (32 * block + k)
  let bits := fun f => Lanes.pack 1 32 fun k => (f (irq k) : Bool).toNat
  .ofNat <| match w with
    | 0 => bits (·.enabled)
    | 1 => bits (·.latch)
    | 2 => bits (·.line)
    | 3 => bits (·.active)
    | 4 => bits (·.edge)
    | 5 | 6 | 7 | 8 => Lanes.pack 8 8 fun k => (irq (8 * (w - 5) + k)).priority
    | _ => Lanes.pack 8 8 fun k =>
      let i := irq (8 * (w - 9) + k)
      if block = 0 then i.sources else i.targets

/-- What `register` answers for a register, and the word of a bank it names. -/
def codeOf (bytes : Nat) (r : Register) : UInt64 × Nat :=
  let code := fun kind (set : Bool) first word =>
    (.ofNat (kind + 2 ^ 8 * set.toNat + 2 ^ 16 * (first / 32) + 2 ^ 24 * word +
      2 ^ 32 * (first % 32) + 2 ^ 40 * bytes), word)
  match r with
  | .control => (1, 0)
  | .type => (2, 0)
  | .implementer => (3, 0)
  | .enable set first => code 4 set first 0
  | .pending set first => code 5 set first 1
  | .active set first => code 6 set first 3
  | .priority first _ => code 7 false first (5 + first % 32 / 8)
  | .targets first _ => code 8 false first (9 + first % 32 / 8)
  | .configuration first => code 9 false first 4
  | .generate => (10, 0)
  | .sgiPending set first _ => code 11 set first (9 + first % 32 / 8)

/-- The widths, and their bytes. -/
def widths : List (Nat × Width) := [(1, .byte), (2, .half), (4, .word), (8, .double)]

/-- Accesses whose registers are read and written: every kind, in a processor's own
bank and in a shared one, at each place a field may begin. -/
def accesses : List (Nat × Nat × Width) :=
  ([0x100, 0x104, 0x180, 0x184, 0x200, 0x204, 0x280, 0x284, 0x300, 0x304, 0x380, 0x384, 0xc00,
    0xc04, 0xc08, 0xc0c, 0x400, 0x404, 0x40c, 0x424, 0x800, 0x804, 0x820, 0x824, 0x83c, 0xf10,
    0xf14, 0xf1c, 0xf20, 0xf2c].map fun offset => (offset, 4, .word)) ++
  [0x400, 0x401, 0x407, 0x41f, 0x436, 0x800, 0x813, 0x820, 0x825, 0x83f, 0xf10, 0xf17, 0xf1a, 0xf20,
    0xf21, 0xf2f].map fun offset => (offset, 1, .byte)

/-- Masks of 32 bits. -/
def masks : List UInt64 := [0, 1, 0x8000, 0x10000, 0x80000000, 0xffffffff, 0xa5c3f00f, 0x5a3c0ff0]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let words : List UInt64 := masks ++ [0x8000000000000001, 0xffffffffffffffff, 0x123456789abcdef0,
    0xf0debc9a78563412]
  let far := [0x1400, 0xfffffffffffffffc, 0x100000100]
  for offset in List.range 0x1010 ++ far do
    for (bytes, width) in widths do
      line 0 [.ofNat offset, .ofNat bytes]
        (some ((Register.ofAccess? offset width).elim 0 fun r => (codeOf bytes r).1.toNat))
  for (offset, bytes, width) in accesses do
    let some r := Register.ofAccess? offset width | continue
    let (code, w) := codeOf bytes r
    let block := r.span.1 / 32
    for processors in [1, 2, 5, 8] do
      let cpu := processors - 1
      for word in (if w < 5 then masks else words) do
        let d := holding processors fun w' => if w' = w then word else 0
        if code % 256 != 5 then
          line 2 [code, word, .ofNat cpu, .ofNat processors] (some (d.readRegister cpu r))
        -- Words 11 and 12 of a processor's own bank hold nothing.
        for value in if block = 0 ∧ w > 10 then [] else words do
          line 1 [code, word, value, .ofNat processors]
            (some (wordOf (d.writeRegister cpu value.toNat r) cpu block w).toNat)
  for block in [0, 1, 31] do
    for latch in masks do
      for level in masks do
        for edge in masks do
          for (senders0, senders1) in ([(0, 0), (1, 0), (0, 0x8000000000000000), (~~~0, ~~~0),
              (0x0100020000040800, 0x8000400020001000), (0x00ff00ff00ff00ff, 1)] :
              List (UInt64 × UInt64)) do
            let d := holding 8 fun
              | 1 => latch
              | 2 => level
              | 4 => edge
              | 9 => senders0
              | 10 => senders1
              | _ => 0
            line 3 [.ofNat block, latch, level, edge, senders0, senders1]
              (some (d.readRegister 0 (.pending true (32 * block))))
  for processors in List.range' 1 8 do
    for cpu in List.range processors do
      let d := holding processors fun _ => 0
      for named in ([0, 1, 0x80, 0x55, 0xff, 0xff00, ~~~0] : List UInt64) do
        for filter in ([0, 1, 2, 3] : List UInt64) do
          let value := named <<< 16 ||| filter <<< 24
          line 4 [value, .ofNat cpu, .ofNat processors] (some (d.sgiTargets cpu value.toNat))
    for blocks in List.range' 1 32 do
      line 7 [.ofNat blocks, .ofNat processors]
        (some ({ Distributor.reset processors (32 * blocks) with }.readRegister 0 .type))
  for i in List.range 32 do
    let n := 32 + i
    for mask in masks do
      let d := holding 8 fun _ => mask
      line 5 [mask, .ofNat i, 1] (some (wordOf (d.acknowledged 0 n 0) 0 1 3).toNat)
      line 5 [mask, .ofNat i, 0] (some (wordOf (d.deactivated 0 n) 0 1 3).toNat)
      for level in masks.drop 5 do
        for edge in masks.drop 5 do
          let d := holding 8 fun
            | 1 => mask
            | 2 => level
            | 4 => edge
            | _ => 0
          for up in [false, true] do
            line 6 [mask, level, edge, .ofNat i, if up then 1 else 0]
              (some (wordOf (d.setLine 0 n up) 0 1 1).toNat)
  -- The senders of an interrupt.
  for i in List.range 64 do
    for word in words do
      let d := holding 8 fun _ => word
      line 5 [word, .ofNat i, 1] (some (wordOf (d.send (i % 8) (i / 8) 1) 0 0 9).toNat)
      line 5 [word, .ofNat i, 0] (some (wordOf (d.acknowledged 0 (i / 8) (i % 8)) 0 0 9).toNat)
