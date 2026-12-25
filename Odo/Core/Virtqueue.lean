-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The split virtqueue: the core

The code that runs.  It reads no memory: the Rust face reads each word once and passes
it in, so what is checked is what is used, whatever the guest writes meanwhile.

A descriptor is two words, the buffer's address and its `detail`: the length in bits
31:0, the flags in 47:32 and the next entry in 63:48.  A walk keeps a bit for each entry
it has met, and a word: the bytes so far, and 2^33 once the device may write.
`Odo.Refinement.Virtqueue` states the calls the face makes and proves that they do what
`Odo.Spec.Virtqueue` says.
-/

namespace Odo.Core.Virtqueue

/-- How many chains wait, or 2^16 if there are more than the queue holds. -/
@[export odo_core_virtqueue_waiting]
def waiting (size published taken : UInt64) : UInt64 :=
  let n := (published - taken) &&& 0xffff
  if n ≤ size then n else 0x10000

/-- Whether a walk may read this entry: 0 if so, 1 if it is out of range, or 2 if the walk
met it before.  `seen` is the word that holds the entry's bit. -/
@[export odo_core_virtqueue_admit]
def admit (entry size seen : UInt64) : UInt64 :=
  if size ≤ entry then 1 else if seen >>> (entry &&& 63) &&& 1 != 0 then 2 else 0

/-- Checks a descriptor against those before it, but not where its buffer lies.  The
answer is the walk's next word, or 2^63 with the reason: it is indirect (0), its buffer
is to be read and follows one to write (1), or the bytes are too many (2). -/
@[export odo_core_virtqueue_check]
def check (detail walk : UInt64) : UInt64 :=
  let bytes := detail % 0x100000000 + walk % 0x200000000
  if detail &&& 0x400000000 != 0 then 0x8000000000000000
  else if detail &&& 0x200000000 == 0 && 0x200000000 ≤ walk then 0x8000000000000001
  else if 0x100000000 < bytes then 0x8000000000000002
  else bytes + (detail &&& 0x200000000)

/-- The word of bits that `admit` was given, with this entry's set. -/
@[export odo_core_virtqueue_mark]
def mark (entry seen : UInt64) : UInt64 := seen ||| (1 : UInt64) <<< (entry &&& 63)

/-- The entry a chain goes on at, or 2^16 if it ends here. -/
@[export odo_core_virtqueue_next]
def next (detail : UInt64) : UInt64 :=
  if detail &&& 0x100000000 == 0 then 0x10000 else detail / 0x1000000000000

/-- The place in a ring that an index means. -/
@[export odo_core_virtqueue_slot]
def slot (size index : UInt64) : UInt64 := index % size

/-- The index after this one. -/
@[export odo_core_virtqueue_advance]
def advance (index : UInt64) : UInt64 := (index + 1) &&& 0xffff

/-- The element of the used ring that gives back the chain that started at `head`. -/
@[export odo_core_virtqueue_element]
def element (head written : UInt64) : UInt64 := head + written * 0x100000000

/-- The count of chains given back and not yet told of, after one more.  2^16 stands for
that many or more. -/
@[export odo_core_virtqueue_owe]
def owe (owed : UInt64) : UInt64 := if owed < 0x10000 then owed + 1 else owed

/-- Whether to interrupt the driver, 1 or 0.  `asked` is what was read of its wish: the
index it named if `named` is not 0, and its flags otherwise. -/
@[export odo_core_virtqueue_signal]
def signal (named asked returned owed : UInt64) : UInt64 :=
  if named == 0 then if owed == 0 then 0 else (asked &&& 1) ^^^ 1
  else if (asked - (returned - owed)) &&& 0xffff < owed then 1 else 0

end Odo.Core.Virtqueue
