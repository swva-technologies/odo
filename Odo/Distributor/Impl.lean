-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The interrupt distributor: the core

The code that runs.  Interrupts are kept by the 32, because a guest reads and
writes most of their state 32 at a time.  A bank is 13 words:

| Word | Holds |
|---|---|
| 0 | who is enabled, one bit an interrupt |
| 1 | who is latched pending |
| 2 | whose line is up |
| 3 | who is active |
| 4 | who is edge-triggered |
| 5 to 8 | the priorities, one byte an interrupt |
| 9 to 12 | the targets, one byte an interrupt |

In a processor's own bank, words 9 and 10 are the senders of its software-generated
interrupts instead, and words 11 and 12 those whose sending it has not received.

The processors' own banks come first, then the shared ones.  `register` turns an
access into a code that says which word of which block of 32 it touches, and
`read` and `write` work on that word.  `Odo.Refinement.Distributor` puts them
together and proves that they do what the specification's distributor does.

A code is, from the lowest bit: the kind in 8 bits, whether the register sets
(not clears) in 8, then in 8 each the block, the word of its bank, the first
interrupt's place in the block and the bytes accessed.  The kinds are:

| Kind | Registers | Kind | Registers |
|---|---|---|---|
| 0 | reserved | 6 | active |
| 1 | `GICD_CTLR` | 7 | priority |
| 2 | `GICD_TYPER` | 8 | targets |
| 3 | `GICD_IIDR` | 9 | configuration |
| 4 | enable | 10 | `GICD_SGIR` |
| 5 | pending | 11 | SGI pending |
-/

namespace Odo.Core.Distributor

-- The parts of a code are at constant places.  Leave those sums to the C compiler:
-- Lean would keep each as a constant for its module initialiser, which never runs.
set_option compiler.extract_closed false

/-- A code, from its parts. -/
@[inline] def code (kind set block word place bytes : UInt64) : UInt64 :=
  kind ||| set <<< 8 ||| block <<< 16 ||| word <<< 24 ||| place <<< 32 ||| bytes <<< 40

/-- Part `i` of a code. -/
@[inline] def part (code i : UInt64) : UInt64 := code >>> (8 * i) &&& 0xff

/-- The code of an access of `bytes` bytes at an offset, or 0 if it is
reserved. -/
@[export odo_core_distributor_register]
def register (offset bytes : UInt64) : UInt64 :=
  let first := offset &&& 0x3ff
  let inBytes := bytes == 1 || bytes == 4 && offset &&& 3 == 0
  let inWords := bytes == 4 && offset &&& 3 == 0
  if offset < 0x400 then
    if !inWords then 0
    else if offset < 0x100 then
      if offset == 0 then 1 else if offset == 4 then 2 else if offset == 8 then 3 else 0
    else
      -- Three pairs of 32 words: a register that sets, then one that clears.
      let pair := (offset - 0x100) >>> 8
      code (4 + pair) ((offset >>> 7 &&& 1) ^^^ 1) (offset >>> 2 &&& 31)
        (if pair == 2 then 3 else pair) 0 4
  else if offset < 0x800 then
    if inBytes then code 7 0 (first >>> 5) ((first >>> 3 &&& 3) + 5) (first &&& 31) bytes else 0
  else if offset < 0xc00 then
    if inBytes then code 8 0 (first >>> 5) ((first >>> 3 &&& 3) + 9) (first &&& 31) bytes else 0
  else if offset < 0xd00 then
    if inWords then code 9 0 (first >>> 3) 4 ((first &&& 4) <<< 2) 4 else 0
  else if offset == 0xf00 then if inWords then 10 else 0
  else if 0xf10 ≤ offset && offset < 0xf30 then
    if inBytes then
      code 11 (offset >>> 5 &&& 1) 0 ((offset >>> 3 &&& 1) + 9) (offset &&& 15) bytes
    else 0
  else 0

/-- What `GICD_TYPER` says of this many blocks of 32 interrupts and this many
processors. -/
@[export odo_core_distributor_type]
def type (blocks processors : UInt64) : UInt64 :=
  (blocks - 1) % 32 + (processors - 1) % 8 * 32

/-- The interrupts of a block that no write enables, disables or makes pending
through the registers of kinds 4 and 5: the software-generated ones. -/
@[inline] def generated (block : UInt64) : UInt64 := if block == 0 then 0xffff else 0

/-- The bits an access covers, from the lowest. -/
@[inline] def span (bytes : UInt64) : UInt64 := if bytes == 1 then 0xff else 0xffffffff

/-- A byte in each of four places. -/
@[inline] def four (byte : UInt64) : UInt64 :=
  byte ||| byte <<< 8 ||| byte <<< 16 ||| byte <<< 24

/-- The processors that exist. -/
@[inline] def everyone (processors : UInt64) : UInt64 := ((1 : UInt64) <<< processors) - 1

/-- Bits 0 to 15 of `x`, moved to the odd places of 32. -/
@[inline] def spread (x : UInt64) : UInt64 :=
  let x := x &&& 0xffff
  let x := (x ||| x <<< 8) &&& 0x00ff00ff
  let x := (x ||| x <<< 4) &&& 0x0f0f0f0f
  let x := (x ||| x <<< 2) &&& 0x33333333
  let x := (x ||| x <<< 1) &&& 0x55555555
  x <<< 1

/-- The odd bits of 32, moved to places 0 to 15. -/
@[inline] def gather (x : UInt64) : UInt64 :=
  let x := x >>> 1 &&& 0x55555555
  let x := (x ||| x >>> 1) &&& 0x33333333
  let x := (x ||| x >>> 2) &&& 0x0f0f0f0f
  let x := (x ||| x >>> 4) &&& 0x00ff00ff
  (x ||| x >>> 8) &&& 0xffff

/-- What processor `cpu` reads where `word` is what the bank holds there.
Nothing is read here from registers of kinds 1 to 3 and 5. -/
@[export odo_core_distributor_read]
def read (code word cpu processors : UInt64) : UInt64 :=
  let kind := part code 0
  let place := part code 4
  if kind == 4 || kind == 6 then word
  else if kind == 9 then spread (word >>> place)
  else if kind == 8 && processors == 1 then 0
  else if kind == 8 && part code 2 == 0 then
    four ((1 : UInt64) <<< cpu) &&& span (part code 5)
  else if kind == 7 || kind == 8 || kind == 11 then
    word >>> (8 * (place &&& 7)) &&& span (part code 5)
  else 0

/-- A bit for each byte of `x` that is not 0. -/
@[inline] def occupied (x : UInt64) : UInt64 :=
  let x := x ||| x >>> 4
  let x := x ||| x >>> 2
  let x := (x ||| x >>> 1) &&& 0x0101010101010101
  let x := (x ||| x >>> 7) &&& 0x0003000300030003
  let x := (x ||| x >>> 14) &&& 0x0000000f0000000f
  (x ||| x >>> 28) &&& 0xff

/-- Which interrupts of a block are pending, from its bank's words 1, 2, 4, 9
and 10. -/
@[export odo_core_distributor_pending]
def pending (block latch line edge senders0 senders1 : UInt64) : UInt64 :=
  let shared : UInt64 := latch ||| (line &&& (edge ^^^ 0xffffffff))
  if block == 0 then
    (shared &&& (0xffff0000 : UInt64)) ||| occupied senders0 ||| occupied senders1 <<< 8
  else shared

/-- What the bank holds in the word an access touches, after a write of
`value`.  The word stays as it is if the register is read-only. -/
@[export odo_core_distributor_write]
def write (code word value processors : UInt64) : UInt64 :=
  let kind := part code 0
  let set := part code 1
  let block := part code 2
  let place := part code 4
  if kind == 4 || kind == 5 || kind == 6 then
    let named := value &&& ((if kind == 6 then 0 else generated block) ^^^ (0xffffffff : UInt64))
    if set == 1 then word ||| named else word &&& (named ^^^ 0xffffffffffffffff)
  else if kind == 9 then
    if block == 0 then word
    else word &&& (((0xffff : UInt64) <<< place) ^^^ 0xffffffffffffffff) ||| gather value <<< place
  else
    let shift := 8 * (place &&& 7)
    let covered := span (part code 5)
    let real := value &&& covered &&& four (everyone processors)
    if kind == 7 then
      word &&& ((covered <<< shift) ^^^ 0xffffffffffffffff) |||
        (value &&& covered &&& 0xf8f8f8f8) <<< shift
    else if kind == 8 && block != 0 && processors != 1 then
      word &&& ((covered <<< shift) ^^^ 0xffffffffffffffff) ||| real <<< shift
    else if kind == 11 then
      if set == 1 then word ||| real <<< shift
      else word &&& ((real <<< shift) ^^^ 0xffffffffffffffff)
    else word

/-- The processors that a write of `value` to `GICD_SGIR` sends to. -/
@[export odo_core_distributor_recipients]
def recipients (value cpu processors : UInt64) : UInt64 :=
  let filter := value >>> 24 &&& 3
  let sender := (1 : UInt64) <<< cpu
  if filter == 0 then value >>> 16 &&& everyone processors
  else if filter == 1 then everyone processors &&& (sender ^^^ 0xff)
  else if filter == 2 then sender
  else 0

/-- `word` with bit `i` as `value` says, 0 or 1. -/
@[export odo_core_distributor_put]
def put (word i value : UInt64) : UInt64 :=
  word &&& (((1 : UInt64) <<< i) ^^^ 0xffffffffffffffff) ||| value <<< i

/-- The senders of eight software-generated interrupts, once their processor receives what
was sent to it. -/
@[export odo_core_distributor_received]
def received (senders sent : UInt64) : UInt64 := senders ||| sent

/-- The latches after interrupt `i`'s line moves to `level`: an edge-triggered
one latches its rise. -/
@[export odo_core_distributor_risen]
def risen (latch line edge i level : UInt64) : UInt64 :=
  latch ||| (level <<< i &&& edge &&& (line ^^^ 0xffffffffffffffff))

/-! ## Delivery -/

/-- `byte` in each of eight places. -/
@[inline] def eight (byte : UInt64) : UInt64 := byte * 0x0101010101010101

/-- Which of eight targets go to processor `cpu`: those whose lowest bit is its. -/
@[inline] def aimed (targets cpu : UInt64) : UInt64 :=
  let own := (1 : UInt64) <<< cpu
  occupied ((targets ^^^ eight own) &&& eight (own * 2 - 1)) ^^^ 0xff

/-- Which interrupts of a block are forwarded to processor `cpu`, from those that
are pending and its bank's words 0, 3 and 9 to 12. -/
@[export odo_core_distributor_forwarded]
def forwarded (block pending enabled active targets0 targets1 targets2 targets3 cpu
    processors : UInt64) : UInt64 :=
  let ready := pending &&& enabled &&& (active ^^^ 0xffffffffffffffff)
  if ready == 0 || block == 0 || processors == 1 then ready
  else
    ready &&& (aimed targets0 cpu ||| aimed targets1 cpu <<< 8 ||| aimed targets2 cpu <<< 16 |||
      aimed targets3 cpu <<< 24)

/-- The better of `best` and interrupt `first + i`, if `ready` has its bit. -/
@[inline] def pick (ready priorities first i best : UInt64) : UInt64 :=
  let key := (priorities >>> (8 * i) &&& 0xff) * 1024 + (first + i)
  if ready >>> i &&& 1 == 1 && key < best then key else best

/-- The most urgent interrupt so far, after the eight from `first`, which must be a
multiple of 8.  An interrupt is written as its priority times 1024 and its number,
so the smaller is the more urgent; all ones is none.  `forwarded` and `held` have a
bit for each interrupt of the block, and `priorities` are those of the eight. -/
@[export odo_core_distributor_urgent]
def urgent (forwarded held priorities first best : UInt64) : UInt64 :=
  let ready := (forwarded &&& (held ^^^ 0xffffffffffffffff)) >>> (first &&& 31)
  if ready &&& 0xff == 0 then best
  else
    let best := pick ready priorities first 0 best
    let best := pick ready priorities first 1 best
    let best := pick ready priorities first 2 best
    let best := pick ready priorities first 3 best
    let best := pick ready priorities first 4 best
    let best := pick ready priorities first 5 best
    let best := pick ready priorities first 6 best
    pick ready priorities first 7 best

/-- Who sent software-generated interrupt `n`, the lowest of several, from the word
of the bank its senders are in. -/
@[export odo_core_distributor_sender]
def sender (senders n processors : UInt64) : UInt64 :=
  let who := senders >>> (8 * (n &&& 7)) &&& everyone processors
  let one := who &&& (0 - who)
  (if one &&& 0xaa == 0 then 0 else 1) + (if one &&& 0xcc == 0 then 0 else 2) +
    (if one &&& 0xf0 == 0 then 0 else 4)

/-- Whether an offer of interrupt `n` that the guest has not acknowledged must be
taken back, 1 or 0.  `forwarded` has a bit for each interrupt of its block, and
`priorities` and `senders` are the words that hold its priority and senders. -/
@[export odo_core_distributor_stale]
def stale (n source priority forwarded priorities senders : UInt64) : UInt64 :=
  let i := 8 * (n &&& 7)
  if forwarded >>> (n &&& 31) &&& 1 == 1 && priorities >>> i &&& 0xff == priority &&
    (16 ≤ n || source < 8 && senders >>> (i + source) &&& 1 == 1) then 0 else 1

end Odo.Core.Distributor
