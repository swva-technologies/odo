-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.VirtioTransport
import tests.WordVectors

/-!
# Virtio transport vectors

Prints inputs of the core's thirteen functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  The functions are `place`
(0), `read`, `write`, `status`, `area`, `enable`, `hears`, `signal`, `renew`, `reset`,
`line`, `stops` and `stopped` (12), each with its words in the core's order.
-/

open Odo.Spec.Decode Odo.Spec.MemoryMap Odo.Spec.VirtioTransport WordVectors

/-- RAM at every address a page can end at. -/
def everywhere : Map := [⟨⟨⟨0⟩, 0xfffffffffffff000⟩, .ram⟩]

/-- Every phase. -/
def phases : List Phase := [.reset, .acknowledged, .driver, .agreed, .live]

/-- Every state of the status register and the interrupt, with one queue.  A reset can wait
for the device only in the first phase. -/
def states : List State := phases.flatMap fun phase =>
  [false, true].flatMap fun failed => [false, true].flatMap fun needsReset =>
    (if phase = .reset then [false, true] else [false]).flatMap fun releasing =>
    (List.range 4).map fun interrupt =>
      ⟨phase, failed, needsReset, releasing, 0, 0, 0, 0, [.reset], interrupt, 0⟩

/-- The core's words for the parts of a state. -/
def statusWord (s : State) : Nat :=
  { s with releasing := false }.status + 32 * s.releasing.toNat + 256 * s.interrupt
/-- The two halves selected. -/
def halvesWord (s : State) : Nat := s.offeredSelect + 2 ^ 32 * s.takenSelect
/-- The queue selected, and the generation. -/
def turnWord (s : State) : Nat := s.queueSelect + 2 ^ 32 * s.generation
/-- A queue's size, and whether it is enabled. -/
def shapeWord (q : Queue) : Nat := q.size + 2 ^ 32 * q.ready.toNat

/-- A state's words in the order of the core's places. -/
def places (s : State) : List Nat :=
  let q := s.queues.headD .reset
  [statusWord s, halvesWord s, turnWord s, s.taken, shapeWord q, q.descriptors, q.available, q.used]

/-- A device with a queue of at most `limit`. -/
def device (offered required limit : Nat) : Device :=
  ⟨0x12345678, 0x9abcdef0, offered, required, [limit]⟩

/-- Every offset that has a register, and some that have none. -/
def offsets : List Nat := (List.range 68).map (4 * ·) ++ [1, 2, 0x13, 0x15, 0x51, 0x71, 0x1070]

/-- What a write to a register concerns, found by trying some. -/
def concern (offset : Nat) (width : Width) : Nat :=
  let queue : Queue := ⟨1, 0, 0, 0, false⟩
  let tries := [(Phase.driver, false, 5), (.agreed, false, 5), (.live, true, 0)].map
    fun (phase, ready, value) =>
      let s : State := ⟨phase, false, false, false, 0, 0, 0, 0, [{ queue with ready }], 1, 0⟩
      (s, write everywhere (device 0 0 8) s offset width value)
  let found := tries.findSome? fun (s, s', effect) => match effect with
    | .reset | .release | .wait => some 8
    | .stop _ => some 9
    | .notify _ => some 10
    | _ =>
      if s'.queues.map (·.ready) != s.queues.map (·.ready) then some 9
      else ((places s).zip (places s')).findIdx? fun (a, b) => a != b
  found.getD 11

/-- Values that a driver may write. -/
def values : List UInt64 :=
  [0, 1, 2, 3, 4, 5, 7, 8, 11, 15, 64, 75, 79, 128, 129, 131, 139, 143, 192, 207, 255, 256, 0x10f,
    0x80000000, 0xffffffff, 0x100000000, 0x123456789abcdef0, 0xffffffffffffffff]

/-- Prints a line of numbers. -/
def say (function : Nat) (inputs : List Nat) (answer : Nat) : IO Unit :=
  line function (inputs.map UInt64.ofNat) (some answer)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for offset in offsets do
    for width in [Width.byte, .half, .word, .double] do
      say 0 [offset, width.bytes] (concern offset width)
  -- Reads, of states that differ in one part.
  let d := device 0x123456789abcdef0 0 0x89abcdef
  let shapes : List Queue := [.reset, ⟨0x89abcdef, 0, 0, 0, true⟩, ⟨7, 0, 0, 0, false⟩]
  let some first := states[2]? | return
  let other := { first with
    offeredSelect := 0xffffffff, takenSelect := 5, generation := 0xfedcba98 }
  let reading := states ++ [0, 1, 2, 3, 0x80000000].map ({ other with offeredSelect := · }) ++
    shapes.map ({ other with queues := [·] }) ++ [{ other with queueSelect := 1 }]
  for offset in offsets do
    for (s, i) in reading.zipIdx do
      for width in if i % 16 = 1 then [Width.byte, .half, .word, .double] else [Width.word] do
        let shape := (s.queues[s.queueSelect]?.map shapeWord).getD 0
        let limit := d.limits[s.queueSelect]?.getD 0
        let identity := d.id + 2 ^ 32 * d.vendor
        say 1 [offset, width.bytes, statusWord s, halvesWord s, turnWord s, identity, d.offered,
          limit,
          shape] (read d s offset width)
  -- Writes that replace one word.
  for (offset, place) in [(0x64, 0), (0x14, 1), (0x24, 1), (0x30, 2), (0x20, 3), (0x38, 4),
      (0x80, 5), (0x84, 5), (0x90, 6), (0x94, 6), (0xa0, 7), (0xa4, 7)] do
    for s in states do
      if place = 0 || s.interrupt = 2 then
        for old in ([0, 0xfedcba9876543210, 0xffffffffffffffff] : List Nat) do
          for ready in [false, true] do
            let q : Queue := ⟨old % 2 ^ 32, old, old, old, ready⟩
            for takenSelect in if place = 3 then [0, 1, 2, 0xffffffff] else [1] do
              let s := { s with
                offeredSelect := old % 2 ^ 32, takenSelect, taken := old
                queueSelect := 0, generation := old / 2 ^ 32, queues := [q] }
              for value in if place = 3 then values.take 3 ++ values.drop 24 else values do
                if (ready = false || 3 ≤ place) && (place ≠ 0 || old = 0) then
                  let after := (write [] d s offset .word value.toNat).1
                  -- A selection that is about to be written is `old` itself.
                  say 2 [offset, value.toNat, (places s).getD place 0, statusWord s, halvesWord s,
                    shapeWord q] ((places after).getD place 0)
  -- The status register.
  let features : List (Nat × Nat × Nat) := [(2 ^ 32, 0, 2 ^ 32), (2 ^ 32 + 1, 1, 2 ^ 32),
    (2 ^ 32 + 1, 1, 2 ^ 32 + 1),
    (2 ^ 32, 0, 0), (2 ^ 32 + 1, 0, 2 ^ 32 + 3), (0, 0, 2 ^ 32), (2 ^ 63 + 2 ^ 32, 2 ^ 63, 2 ^ 32)]
  for s in states do
    for value in values ++ (List.range 256).map UInt64.ofNat do
      let given := features.take (if value % 64 = 11 then features.length else 1)
      for (offered, required, taken) in given do
        if s.interrupt = 0 || value.toNat < 16 then
          let d := device offered required 8
          let (after, effect) := writeStatus d { s with taken } value.toNat
          let told := match effect with
            | .reset => 1
            | .start => 2
            | .release => 3
            | .wait => 4
            | _ => 0
          say 3 [statusWord s, value.toNat, offered, required, taken]
            (statusWord after + 65536 * told)
  -- A queue's areas.
  let addresses : List Nat := [0, 0x7ffffffffffffff0] ++ (List.range 17).map (0x40000000 + ·)
  for size in [0, 1, 2, 3, 4, 6, 8, 255, 256, 257, 0x8000, 0x8001, 0x40000000, 0x80000000,
      0xffffffff] do
    for limit in [0, 1, 2, 4, 255, 256, 0x8000, 0x7fffffff, 0x80000000, 0xffffffff] do
      for ready in [false, true] do
        for address in addresses do
          for which in List.range 3 do
            let at_ := fun i => if i = which then address else 0
            let q : Queue := ⟨size, at_ 0, at_ 1, at_ 2, ready⟩
            let length := match q.areas[which]? with
              | some (_, _, length) => length
              | none => 0
            say 4 [which, address, shapeWord q, limit]
              (if q.valid everywhere limit then length else 0)
  for s in states do
    for size in [1, 2, 64, 0x8000, 0x80000000] do
      for ready in [false, true] do
        let q : Queue := ⟨size, 0, 0, 0, ready⟩
        for usable in [0, 1] do
          for value in ([0, 1, 2, 3, 0xfffffffe, 0x100000000] : List Nat) do
            let limit := if usable = 1 then 0x80000000 else 0
            let s := { s with queues := [q] }
            let after := setReady everywhere (device 0 0 limit) s (value % 2 == 1)
            say 5 [statusWord s, value, shapeWord q, usable] ((after.queues.map shapeWord).headD 0)
            if usable = 1 then
              let told := readyEffect s (value % 2 == 1)
              say 11 [statusWord s, value, shapeWord q] (decide (told = .stop 0)).toNat
        let after := ({ s with queues := [q] } : State).stopped 0
        say 12 [statusWord s, shapeWord q] ((after.queues.map shapeWord).headD 0)
        let heard := (write [] (device 0 0 0) { s with queues := [q] } 0x50 .word 0).2
        say 6 [statusWord s, shapeWord q] (decide (heard = .notify 0)).toNat
    for (after, cause) in [s.usedBuffer, s.configurationChanged, s.broken, s.released].zipIdx do
      say 7 [statusWord s, cause] (statusWord after)
    say 10 [statusWord s] s.line.toNat
  for queueSelect in [0, 1, 0xffffffff] do
    for generation in [0, 1, 0x7fffffff, 0xfffffffe, 0xffffffff] do
      let s := { first with queueSelect, generation }
      say 8 [turnWord s] (turnWord s.configurationChanged)
      say 9 [turnWord s] (turnWord (State.reset d generation))
