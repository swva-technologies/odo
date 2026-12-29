-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# One terminal for many machines: the core

The code that runs.  It says what is shown of each byte, where a stream's rows go and who hears
what is typed.  The Rust face keeps the rows.
-/

namespace Odo.Core.Multiplexer

/-- What is shown of a byte in a stream.  Where the stream is in an escape sequence is 0 for in none, 1 for
after its first character, 2 for in an order and 3 for in a text.  The answer's lowest byte says where it is then, the
next is 0 for nothing, 1 for a character and 2 for the end of the row, and the next is the character. -/
@[export odo_core_multiplexer_clean]
def clean (escape byte : UInt64) : UInt64 :=
  if byte == 10 then 0x200
  else if byte == 27 then 1
  else if escape == 0 then
    if 32 ≤ byte && byte ≤ 126 then (0x100 : UInt64) ||| (byte <<< 16)
    else if byte == 9 then 0x200100
    else if 192 ≤ byte then 0x3f0100
    else 0
  else if escape == 1 then
    if byte == 91 then 2
    else if byte == 93 || byte == 80 || byte == 88 || byte == 94 || byte == 95 then 3
    else if 32 ≤ byte && byte ≤ 47 then 1
    else 0
  else if escape == 2 then if 32 ≤ byte && byte ≤ 63 then 2 else 0
  else if byte == 7 then 0 else 3

/-- Where a stream's rows go while stream `focus` is chosen: 0 if they are shown when they are whole, 1 if they are
shown at the bottom, 2 if they are shown above that, and 3 if they are not shown. -/
@[export odo_core_multiplexer_place]
def place (focus stream : UInt64) : UInt64 :=
  if focus == 0 then 0 else if stream == focus then 1 else if stream == 0 then 2 else 3

/-- Who hears after a byte is typed, and above bit 8 who hears that byte, or 0 for nobody. -/
@[export odo_core_multiplexer_hear]
def hear (focus machines byte : UInt64) : UInt64 :=
  if focus == 0 then
    -- A digit from 1 to 9 that a machine has.
    if 49 ≤ byte && byte ≤ 57 && byte - 49 < machines then byte - 48 else 0
  else if byte == 29 then 0
  else focus ||| (focus <<< 8)

end Odo.Core.Multiplexer
