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

The code that runs.  Every field has a word to itself, so what there is to
decide is whether a frame carries a message, and of which kind.
`Odo.Refinement.Message` proves that the answer is the specification's.
-/

namespace Odo.Core.Message

/-- The message-info word of a kind, 1 to 5; 0 for any other number. -/
@[export odo_core_message_info]
def info (kind : UInt64) : UInt64 :=
  if kind == 1 then 0x1004
  else if kind == 2 then 0x2004
  else if kind == 3 then 0x3001
  else if kind == 4 then 0x4001
  else if kind == 5 then 0x5004
  else 0

/-- Whether the fields of an access are in range: its width in bytes, whether
it writes, and its value. -/
@[inline] def accessOk (bytes write value : UInt64) : Bool :=
  if write == 0 then
    value == 0 && (bytes == 1 || bytes == 2 || bytes == 4 || bytes == 8)
  else
    write == 1 &&
      ((bytes == 1 && value >>> 8 == 0) || (bytes == 2 && value >>> 16 == 0) ||
        (bytes == 4 && value >>> 32 == 0) || bytes == 8)

/-- The kind of the message a frame carries, or 0 to refuse it.  The words are
the message-info word and the four message registers. -/
@[export odo_core_message_kind]
def kind (info first second third fourth : UInt64) : UInt64 :=
  if info == 0x1004 then (if accessOk second third fourth then 1 else 0)
  else if info == 0x2004 then 2
  else if info == 0x3001 then 3
  else if info == 0x4001 then (if first - 1 < 5 then 4 else 0)
  else if info == 0x5004 then 5
  else 0

end Odo.Core.Message
