-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The guest's address map: the core

The code that runs.  The table is the caller's, sorted by address: the caller
reads each line of it and passes the words in, so the core reads no memory.
`Odo.Refinement.MemoryMap` proves that a table built through `append` and
searched by `search` and `narrow` gives the specification's answers.

A region's use is a word: 0 is RAM, 1 is ROM, and `2 + i` is the emulated
device `i`.
-/

namespace Odo.Core.MemoryMap

/-- Adds a region above `limit`, the end of the table's last one (0 if it is
empty).  The answer is the new end, or a refusal's `OdoError.code`, which is
less than a page. -/
@[export odo_core_map_append]
def append (limit base size : UInt64) : UInt64 :=
  if size == 0 then 2
  else if base % 0x1000 != 0 || size % 0x1000 != 0 then 1
  else if base + size < base then 2
  else if base < limit then 3
  else base + size

/-- A search between the positions `low` and `high`: 0 in bits 63:48 and `low`
in 15:0 once they meet; otherwise 1, the position to probe in 47:32, `high` in
31:16 and `low`. -/
@[inline] def state (low high : UInt64) : UInt64 :=
  if low < high then
    0x1000000000000 + (low + high) / 2 * 0x100000000 + high * 0x10000 + low
  else low

/-- Begins a search of a table of `count` lines, fewer than 2^16. -/
@[export odo_core_map_search]
def search (count : UInt64) : UInt64 := state 0 count

/-- Continues a search for `address`, given the base of the region probed.  It
ends at the number of regions that begin at or below `address`. -/
@[export odo_core_map_narrow]
def narrow (search base address : UInt64) : UInt64 :=
  let probe := search / 0x100000000 % 0x10000
  if base ≤ address then state (probe + 1) (search / 0x10000 % 0x10000)
  else state (search % 0x10000) probe

/-- The offset in a region of `length` bytes at `address`, or a refusal: the
last word of the address space for bytes that begin outside it, the one before
that for bytes that run past its end. -/
@[inline] def within (address base size length : UInt64) : UInt64 :=
  let offset := address - base
  if address < base || size ≤ offset then 0xffffffffffffffff
  else if size - offset < length then 0xfffffffffffffffe
  else offset

/-- Resolves an access an instruction made, in the one region that can hold it.
`access` is the base-two logarithm of its width, plus 4 if it writes.  The
answer is `within`'s, or 2^64 - 3 if the region's use does not allow the
access, or 2^64 - 4 if a device's register is accessed misaligned. -/
@[export odo_core_map_access]
def access (address base size use access : UInt64) : UInt64 :=
  let length := (1 : UInt64) <<< (access &&& 3)
  let offset := within address base size length
  if 0xfffffffffffffffe ≤ offset || use == 0 then offset
  else if use == 1 then if access &&& 4 == 0 then offset else 0xfffffffffffffffd
  else if offset % length == 0 then offset
  else 0xfffffffffffffffc

/-- Resolves a buffer of `length` bytes, which must be RAM, as `access` does. -/
@[export odo_core_map_buffer]
def buffer (address base size use length : UInt64) : UInt64 :=
  let offset := within address base size length
  if 0xfffffffffffffffe ≤ offset || use == 0 then offset else 0xfffffffffffffffd

end Odo.Core.MemoryMap
