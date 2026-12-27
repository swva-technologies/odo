-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The switch between machines: the core

The code that runs.  It answers for one port at a time whether a frame goes out there, and the
Rust face asks it for each.  Where frames may flow from a port is a word: bit `j` says that they
may flow to port `j`.
-/

namespace Odo.Core.Switch

/-- 1 if a frame that comes in at port `i` goes out at port `j`, and 0 if not.  `flows` is port
`i`'s word, `own` its address, `address` that of port `j`, and the others are the frame's. -/
@[export odo_core_switch_delivers]
def delivers (flows i j own address destination source : UInt64) : UInt64 :=
  if i != j && j < 64 && (flows >>> j) &&& 1 == 1 && source == own &&
    (destination &&& 1 == 1 || destination == address) then 1 else 0

end Odo.Core.Switch
