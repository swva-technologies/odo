-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Delivery.Spec
import Odo.Distributor.Spec
import tests.WordVectors

/-!
# Interrupt distributor vectors

Prints inputs of the core's twelve functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`register`, 1 is `write`, 2 is `read`, 3 is `pending`, 4 is `recipients`, 5 is
`put`, 6 is `risen`, 7 is `type`, 8 is `forwarded`, 9 is `urgent`, 10 is `sender`,
11 is `stale` and 12 is `received`, each with its words in the core's order.

A bank is described in `Odo/Distributor/Impl.lean`.  Here `holding` makes the
specification's distributor from one, and `wordOf` reads a word of one back.
-/

open Odo.Spec Odo.Spec.Decode Odo.Spec.Distributor Odo.Spec.Delivery WordVectors

/-- A distributor whose every bank has these words. -/
def holding (processors : Nat) (word : Nat → UInt64) : Distributor where
  processors := processors
  lines := 1024
  enabled := false
  irq :=
    -- Read once, because a vector looks at up to 32 interrupts.
    let words := (Array.range 13).map word
    fun _ n =>
    let bit := fun w => words.getD w 0 >>> .ofNat (n % 32) &&& 1 == 1
    let byte := fun w => (words.getD (w + n % 32 / 8) 0 >>> .ofNat (8 * (n % 8)) &&& 0xff).toNat
    { enabled := bit 0, latch := bit 1, line := bit 2, active := bit 3, edge := bit 4
      priority := byte 5
      targets := if n < 32 then 0 else byte 9
      sources := if n < 16 then byte 9 else 0
      sent := if n < 16 then byte 11 else 0 }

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
      if block ≠ 0 then (irq (8 * (w - 9) + k)).targets
      else if w < 11 then (irq (8 * (w - 9) + k)).sources
      else (irq (8 * (w - 11) + k)).sent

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

/-- An interrupt that is forwarded to processor 0 if `ready`. -/
def forwardedIf (ready : Bool) (priority sources : Nat) : Irq where
  enabled := ready
  latch := true
  line := false
  active := false
  priority := priority
  targets := 1
  edge := true
  sources := sources
  sent := 0

/-- What is offered, and what is taken back. -/
def deliveries (words : List UInt64) : IO Unit := do
  for block in [0, 1, 31] do
    for processors in [1, 2, 5, 8] do
      for cpu in List.range processors do
        for (latch, enabled, active) in ([(~~~0, ~~~0, 0), (~~~0, 0xa5c3f00f, 0x80000001),
            (0x5a3c0ff0, ~~~0, 0xffff), (0, ~~~0, 0), (~~~0, ~~~0, ~~~0)] :
            List (UInt64 × UInt64 × UInt64)) do
          for (low, high) in words.zip (words.drop 4 ++ words) do
            let d := { holding processors fun
              | 0 => enabled
              | 1 => latch
              | 3 => active
              | 4 => ~~~0
              | 9 => low
              | 10 => high
              | 11 => low ^^^ high
              | 12 => low + high
              | _ => 0 with enabled := true }
            let bits := fun f => Lanes.pack 1 32 fun k => (f (32 * block + k) : Bool).toNat
            line 8 [.ofNat block, .ofNat (bits fun n => (d.get cpu n).pending n),
                enabled &&& 0xffffffff, active, low, high, low ^^^ high, low + high, .ofNat cpu,
                .ofNat processors]
              (some (bits (forwards d cpu)))
  for first in [0, 8, 16, 24, 32, 40, 992, 1016] do
    for ready in ([0, ~~~0, 0xa5c3f00f, 0x01018080] : List UInt64) do
      for held in ([0, ~~~0, 0x5a3c0ff0, 0x11111111] : List UInt64) do
        for priorities in words do
          for before in (if first = 0 then [none] else [none, some 0, some 0x80, some 0xff]) do
            -- The best so far is the interrupt just before.
            let d : Distributor :=
              { processors := 1, lines := 1024, enabled := true
                irq := fun _ n =>
                  if first ≤ n ∧ n < first + 8 then
                    forwardedIf (ready.toNat.testBit (n % 32))
                      (Lanes.lane 8 priorities.toNat (n % 8)) 1
                  else forwardedIf (before.isSome && n + 1 == first) (before.getD 0) 1 }
            let holds := (List.range 8).filterMap fun i =>
              if held.toNat.testBit ((first + i) % 32) then
                some { number := first + i, source := 0, priority := 0, progress := .active : Held }
              else none
            let key := fun
              | none => 2 ^ 64 - 1
              | some n => (d.get 0 n).priority * 1024 + n
            line 9 [ready, held, priorities, .ofNat first,
                .ofNat (key (before.map fun _ => first - 1))]
              (some (key (selectBelow d 0 holds (first + 8))))
  for processors in List.range' 1 8 do
    for n in List.range 16 do
      for senders in words do
        let d := holding processors fun _ => senders
        line 10 [senders, .ofNat n, .ofNat processors] (some (offer d 0 n).source)
  for n in [0, 5, 7, 8, 15, 16, 31, 32, 39, 1023] do
    for source in [0, 1, 7, 8, 64, 2 ^ 64 - 1] do
      for priority in [0, 0x80, 0xff, 0x100] do
        for ready in ([0, ~~~0, 0xa5c3f00f] : List UInt64) do
          for priorities in [0, 0x8080808080808080, ~~~0] do
            for senders in words do
              let byte := fun w : UInt64 => Lanes.lane 8 w.toNat (n % 8)
              let d : Distributor :=
                { processors := 8, lines := 1024, enabled := true
                  irq := fun _ _ => forwardedIf (ready.toNat.testBit (n % 32)) (byte priorities)
                    (byte senders) }
              line 11 [.ofNat n, .ofNat source, .ofNat priority, ready, priorities, senders]
                (some (stale d 0 { number := n, source, priority, progress := .pending }).toNat)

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
        for value in words do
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
  -- The senders of an interrupt, and those whose sending has not arrived.
  for i in List.range 64 do
    for word in words do
      let d := holding 8 fun _ => word
      line 5 [word, .ofNat i, 1] (some (wordOf (d.send (i % 8) (i / 8) 1) 0 0 11).toNat)
      line 5 [word, .ofNat i, 0] (some (wordOf (d.acknowledged 0 (i / 8) (i % 8)) 0 0 9).toNat)
  for senders in words do
    for sent in words do
      let d := holding 8 fun
        | 9 => senders
        | 11 => sent
        | _ => 0
      line 12 [senders, sent] (some (wordOf (d.received 0) 0 0 9).toNat)
  deliveries words
