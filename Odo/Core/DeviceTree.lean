-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The guest's device tree: the core

The code that runs.  The tree is written one 32-bit word at a time, and `word`
gives any of them from the guest's description, so nothing is kept between two.

The trees of all guests are one template of 167 words, that of a guest with one
processor and a command line of one word, in which:

* word 56 is the command line's, and there are as many as it needs;
* words 87 to 110 are a processor's node, repeated for each;
* a few words hold what differs between guests.

`Odo.Refinement.DeviceTree` proves that the words are those of the
specification's tree for every guest that `length` and `fits` accept.
-/

namespace Odo.Core.DeviceTree

/-- How many bytes the tree has for this many processors and bytes of command
line, or 0 if a guest cannot have them. -/
@[export odo_core_device_tree_length]
def length (processors text : UInt64) : UInt64 :=
  if processors - 1 < 8 && text < 2048 then 4 * (143 + text / 4 + 24 * processors) else 0

/-- 1 if RAM of this size, from 1 GiB, is whole pages within a guest's addresses
and holds the initial file system from `start` to `stop`. -/
@[export odo_core_device_tree_fits]
def fits (ram start stop : UInt64) : UInt64 :=
  if ram != 0 && ram % 0x1000 == 0 && ram ≤ 0xffc0000000 && 0x40000000 ≤ start &&
    start ≤ stop && stop ≤ 0x40000000 + ram then 1 else 0

/-- Words `2 * k` and `2 * k + 1` of the template, the first in the high half,
with 0 for what differs between guests.  The compiler makes a table of it. -/
@[inline] def template (k : UInt64) : UInt64 :=
  -- The header, and no memory reserved.
  if k == 0 then 0xd00dfeed00000000 else if k == 1 then 0x3800000000
  else if k == 2 then 0x2800000011 else if k == 3 then 0x1000000000
  else if k == 4 then 0x8c00000000 else if k == 5 then 0x0 else if k == 6 then 0x0
  -- The root.
  else if k == 7 then 0x100000000 else if k == 8 then 0x300000004 else if k == 9 then 0x2
  else if k == 10 then 0x300000004 else if k == 11 then 0x1000000002
  else if k == 12 then 0x300000012 else if k == 13 then 0x1c6f646f2c
  else if k == 14 then 0x7669727475616c2d else if k == 15 then 0x626f617264000000
  else if k == 16 then 0x300000012 else if k == 17 then 0x284f646f20
  else if k == 18 then 0x7669727475616c20 else if k == 19 then 0x626f617264000000
  -- `chosen`.
  else if k == 20 then 0x163686f73 else if k == 21 then 0x656e000000000003
  else if k == 22 then 0x800000030 else if k == 23 then 0x0 else if k == 24 then 0x300000008
  else if k == 25 then 0x4400000000 else if k == 26 then 0x3 else if k == 27 then 0x58
  else if k == 28 then 0x2
  -- `memory`.
  else if k == 29 then 0x16d656d6f else if k == 30 then 0x7279403430303030
  else if k == 31 then 0x3030300000000003 else if k == 32 then 0x700000064
  else if k == 33 then 0x6d656d6f72790000 else if k == 34 then 0x300000010
  else if k == 35 then 0x7000000000 else if k == 36 then 0x4000000000000000
  else if k == 37 then 0x2
  -- `cpus`.
  else if k == 38 then 0x163707573 else if k == 39 then 0x3 else if k == 40 then 0x400000000
  else if k == 41 then 0x100000003 else if k == 42 then 0x400000010
  -- A processor, from the second word on.
  else if k == 43 then 0x1 else if k == 44 then 0x6370754000000000
  else if k == 45 then 0x300000004 else if k == 46 then 0x6463707500
  else if k == 47 then 0x30000000f else if k == 48 then 0x1c61726d2c
  else if k == 49 then 0x636f727465782d61 else if k == 50 then 0x3736000000000003
  else if k == 51 then 0x400000070 else if k == 52 then 0x3 else if k == 53 then 0x500000074
  else if k == 54 then 0x7073636900000000
  -- The end of `cpus`, then `psci`.
  else if k == 55 then 0x200000002 else if k == 56 then 0x170736369 else if k == 57 then 0x3
  else if k == 58 then 0x1a0000001c else if k == 59 then 0x61726d2c70736369
  else if k == 60 then 0x2d312e300061726d else if k == 61 then 0x2c707363692d302e
  else if k == 62 then 0x3200000000000003 else if k == 63 then 0x400000084
  else if k == 64 then 0x6876630000000002
  -- The end, then the strings block.
  else if k == 65 then 0x200000009 else if k == 66 then 0x2361646472657373
  else if k == 67 then 0x2d63656c6c730000 else if k == 68 then 0x2373697a652d6365
  else if k == 69 then 0x6c6c7300636f6d70 else if k == 70 then 0x617469626c650000
  else if k == 71 then 0x6d6f64656c000000 else if k == 72 then 0x6c696e75782c696e
  else if k == 73 then 0x697472642d737461 else if k == 74 then 0x727400006c696e75
  else if k == 75 then 0x782c696e69747264 else if k == 76 then 0x2d656e6400000000
  else if k == 77 then 0x626f6f7461726773 else if k == 78 then 0x64657669
  else if k == 79 then 0x63655f7479706500 else if k == 80 then 0x72656700656e6162
  else if k == 81 then 0x6c652d6d6574686f else if k == 82 then 0x640000006d657468
  else 0x6f64000000000000

/-- Word `k` of the template, filled in for a guest.  `size` is the tree's length
in words and `i` the processor whose node the word is in. -/
@[inline] def fill (k size i text ram start stop : UInt64) : UInt64 :=
  if k == 1 then 4 * size
  else if k == 3 then 4 * (size - 35)
  else if k == 9 then 4 * (size - 49)
  else if k == 46 then start >>> 32
  else if k == 47 then start % 0x100000000
  else if k == 51 then stop >>> 32
  else if k == 52 then stop % 0x100000000
  else if k == 54 then text + 1
  else if k == 73 then ram >>> 32
  else if k == 74 then ram % 0x100000000
  -- The digit in the processor's name, and its number.
  else if k == 89 then (48 + i) <<< 24
  else if k == 104 then i
  else if k % 2 == 0 then template (k / 2) >>> 32
  else template (k / 2) % 0x100000000

/-- Word `n` of the tree.  From `2 ^ 32` the answer means a word of the command
line and the zeros after it, counted from there. -/
@[export odo_core_device_tree_word]
def word (n processors text ram start stop : UInt64) : UInt64 :=
  let texts := text / 4 + 1
  if n - 56 < texts then 0x100000000 + (n - 56)
  else
    -- Where the word would be if the command line had one.
    let j := if n < 56 then n else n - texts + 1
    let i := (j - 87) / 24
    let k :=
      if i < processors then 87 + (j - 87) % 24
      else if j < 87 then j
      else j - 24 * (processors - 1)
    fill k (142 + texts + 24 * processors) i text ram start stop

end Odo.Core.DeviceTree
