-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The keyboard and pointer devices: the core

The code that runs.  A device's configuration is 17 words of 8 bytes: the first holds the
question that the driver asked last and the answer's length, and the others the answer.  The
Rust face keeps the question, as the number `select + 256 * detail`.

A device is 0 for the keyboard and 1 for the pointer.
-/

namespace Odo.Core.VirtioInput

/-- How many bytes the answer to a question has. -/
@[inline] def length (device question : UInt64) : UInt64 :=
  if device == 0 then
    if question == 0x0001 then 12
    else if question == 0x0003 then 8
    else if question == 0x0111 then 32
    else if question == 0x1411 then 1
    else 0
  else if question == 0x0001 then 11
  else if question == 0x0003 then 8
  else if question == 0x0111 then 35
  else if question == 0x0211 then 2
  else if question == 0x0311 then 1
  else if question == 0x0012 then 20
  else if question == 0x0112 then 20
  else 0

/-- Bytes `8 * n` to `8 * n + 7` of the answer to a question. -/
@[inline] def answer (device question n : UInt64) : UInt64 :=
  if device == 0 then
    -- Its name.
    if question == 0x0001 then
      if n == 0 then 0x6279656b206f644f else if n == 1 then 0x6472616f else 0
    -- Its bus, maker, product and version.
    else if question == 0x0003 then if n == 0 then 0x0001000100000006 else 0
    -- Its keys, 1 to 248.
    else if question == 0x0111 then
      if n == 0 then 0xfffffffffffffffe
      else if n < 3 then 0xffffffffffffffff
      else if n == 3 then 0x01ffffffffffffff
      else 0
    else if question == 0x1411 then if n == 0 then 3 else 0
    else 0
  else if question == 0x0001 then
    if n == 0 then 0x6e696f70206f644f else if n == 1 then 0x726574 else 0
  else if question == 0x0003 then if n == 0 then 0x0001000200000006 else 0
  -- Its buttons, wheels and axes.
  else if question == 0x0111 then if n == 4 then 0x70000 else 0
  else if question == 0x0211 then if n == 0 then 0x140 else 0
  else if question == 0x0311 then if n == 0 then 3 else 0
  -- The least and the last place on either axis.
  else if question == 0x0012 then if n == 0 then 0x7fff00000000 else 0
  else if question == 0x0112 then if n == 0 then 0x7fff00000000 else 0
  else 0

/-- Word `n` of a device's configuration. -/
@[export odo_core_input_configuration]
def configuration (device question n : UInt64) : UInt64 :=
  if n == 0 then question ||| (length device question <<< 16)
  else if n < 17 then answer device question (n - 1)
  else 0

/-- The question after a write of `size` bytes to the configuration. -/
@[export odo_core_input_question]
def question (question offset size value : UInt64) : UInt64 :=
  if size != 1 then question
  else if offset == 0 then (question >>> 8 <<< 8) ||| (value &&& 0xff)
  else if offset == 1 then (question &&& 0xff) ||| ((value &&& 0xff) <<< (8 : UInt64))
  else question

/-- An event as the device writes it, for its type, its code and its value; every bit is set if
the device may not say it. -/
@[export odo_core_input_event]
def event (device type code value : UInt64) : UInt64 :=
  let may :=
    if type == 0 then code == 0 && value == 0
    else if type == 1 then
      value ≤ 1 && if device == 0 then code - 1 < 248 else code - 0x110 < 3
    else if device == 0 then false
    else if type == 2 then (code == 6 || code == 8) && value ≤ 0xffffffff
    else type == 3 && code ≤ 1 && value ≤ 32767
  if may then type ||| (code <<< 16) ||| (value <<< 32) else 0xffffffffffffffff

end Odo.Core.VirtioInput
