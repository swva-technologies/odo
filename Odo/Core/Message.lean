-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Messages between Odo's programs: the core

The code that runs.  It makes a message's first word from its halves, takes
the word apart again, and decides whether a frame carries a message.
`Odo.Refinement.Message` proves that the answers are the specification's.
-/

namespace Odo.Core.Message

/-- A first word, from its low half and its high half. -/
@[export odo_core_message_pack]
def pack (kind detail : UInt64) : UInt64 := kind + (detail <<< 32)

/-- The high half of a first word. -/
@[export odo_core_message_detail]
def detail (first : UInt64) : UInt64 := first >>> 32

/-- Whether an access's high half and value are in range. -/
@[inline] def accessOk (detail value : UInt64) : Bool :=
  if detail == 1 || detail == 2 || detail == 4 || detail == 8 then value == 0
  else (detail == 257 && value >>> 8 == 0) || (detail == 258 && value >>> 16 == 0) ||
    (detail == 260 && value >>> 32 == 0) || detail == 264

/-- The kind of the message a frame carries, or 0 to refuse it.  The words are
the message-info word and the four message registers. -/
@[export odo_core_message_kind]
def kind (info first second third fourth : UInt64) : UInt64 :=
  let low := first &&& 0xffffffff
  let high := first >>> 32
  if info != 4 then 0
  else if low == 1 then (if fourth == 0 && accessOk high third then 1 else 0)
  else if low == 2 then 2
  else if low == 3 then (if high == 0 && third == 0 && fourth == 0 then 3 else 0)
  else if low == 4 then
    (if second == 0 && third == 0 && fourth == 0 && high - 1 < 5 then 4 else 0)
  else if low == 5 then 5
  else 0

end Odo.Core.Message
