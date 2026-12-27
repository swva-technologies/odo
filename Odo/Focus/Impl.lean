-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Who hears the keyboard: the core

The code that runs.  Keys and buttons that are held are the bits of five words: the key with
code `c` is bit `c % 64` of word `c / 64`.  The core looks at one word at a time, and the Rust
face keeps the words and who hears.
-/

namespace Odo.Core.Focus

/-- The bit of a key in its word. -/
@[inline] def bit (code : UInt64) : UInt64 := 1 <<< (code &&& 63)

/-- What to do when a key goes down (`down` is 1) or up (0): 0 for nothing, 1 to tell the
listener, and 2 if this ends the chord, for the focus to go back to Odo.  `held` and `told` are
the key's words of what is held and of what the listener was told, and `first` and `second` are
the first two words of what is held. -/
@[export odo_core_focus_key]
def key (code down held told first second : UInt64) : UInt64 :=
  if down == 0 then if told &&& bit code == 0 then 0 else 1
  else if (code == 0 || 248 < code) && (code < 0x110 || 0x112 < code) then 0
  else if held &&& bit code != 0 then 0
  -- Control is 29 or 97, and Alt is 56 or 100.
  else if code == 1 && (first &&& 0x20000000 != 0 || second &&& 0x200000000 != 0) &&
      (first &&& 0x100000000000000 != 0 || second &&& 0x1000000000 != 0) then 2
  else 1

/-- A key's word after it goes down or up. -/
@[export odo_core_focus_mark]
def mark (code down word : UInt64) : UInt64 :=
  if down == 0 then word &&& ~~~bit code else word ||| bit code

/-- `width` if the word's lowest `width` bits are 0, and 0 if not. -/
@[inline] def empty (word mask width : UInt64) : UInt64 := if word &&& mask == 0 then width else 0

/-- The first key in a word that a listener believes other than it is: its bit's number, and 64
more if it is held.  128 if there is none. -/
@[export odo_core_focus_differs]
def differs (before now : UInt64) : UInt64 :=
  let word := before ^^^ now
  if word == 0 then 128
  else
    let a := empty word 0xffffffff 32
    let b := a + empty (word >>> a) 0xffff 16
    let c := b + empty (word >>> b) 0xff 8
    let d := c + empty (word >>> c) 0xf 4
    let e := d + empty (word >>> d) 3 2
    let f := e + empty (word >>> e) 1 1
    f + ((now >>> f) &&& 1) * 64

end Odo.Core.Focus
