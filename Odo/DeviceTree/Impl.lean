-- SPDX-License-Identifier: MIT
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

The trees of all guests are one template of 379 words, that of a guest with one
processor, a command line of one word, a console and a disk, in which:

* word 60 is the command line's, and there are as many as it needs;
* words 91 to 114 are a processor's node, repeated for each;
* words 201 to 228 are the console's node, left out for a guest without one;
* words 229 to 307 are the nodes of the disk and its pool, left out for a guest
  without one, and so are the last 10, the names that only those nodes have;
* a few words hold what differs between guests.

`Odo.Refinement.DeviceTree` proves that the words are those of the
specification's tree for every guest that `length` and `fits` accept.
-/

namespace Odo.Core.DeviceTree

/-- How many words the console's node takes in a tree: none if there is no console, which is
0. -/
@[inline] def consoleWords (console : UInt64) : UInt64 := if console == 0 then 0 else 28

/-- How many words the nodes of the disk and its pool take in a tree: none if there is no
disk, which is 0. -/
@[inline] def diskWords (disk : UInt64) : UInt64 := if disk == 0 then 0 else 79

/-- How many words the names of a tree's properties take. -/
@[inline] def nameWords (disk : UInt64) : UInt64 := if disk == 0 then 59 else 69

/-- How many bytes the tree has for this many processors and bytes of command
line, with a console and a disk unless those are 0, or 0 if a guest cannot have them. -/
@[export odo_core_device_tree_length]
def length (processors text console disk : UInt64) : UInt64 :=
  if processors - 1 < 8 && text < 2048 then
    4 * (179 + text / 4 + 24 * processors + consoleWords console + diskWords disk + nameWords disk)
  else 0

/-- 1 if RAM of this size, from 1 GiB, is whole pages within a guest's addresses
and holds the initial file system from `start` to `stop`, beyond the pool if there is a
disk. -/
@[export odo_core_device_tree_fits]
def fits (ram start stop disk : UInt64) : UInt64 :=
  if ram != 0 && ram % 0x1000 == 0 && ram ≤ 0x7fc0000000 &&
    (if disk == 0 then 0x40000000 else 0x40800000) ≤ start &&
    start ≤ stop && stop ≤ 0x40000000 + ram then 1 else 0

/-- `template` as far as `psci`. -/
@[inline] def templateStart (k : UInt64) : UInt64 :=
  -- The header, and no memory reserved.
  if k == 0 then 0xd00dfeed00000000 else if k == 1 then 0x3800000000
  else if k == 2 then 0x2800000011 else if k == 3 then 0x1000000000 else if k == 4 then 0xec00000000
  else if k == 5 then 0x0 else if k == 6 then 0x0
  -- The root.
  else if k == 7 then 0x100000000 else if k == 8 then 0x300000004 else if k == 9 then 0x2
  else if k == 10 then 0x300000004 else if k == 11 then 0x1000000002
  else if k == 12 then 0x300000012 else if k == 13 then 0x1c6f646f2c
  else if k == 14 then 0x7669727475616c2d else if k == 15 then 0x626f617264000000
  else if k == 16 then 0x300000012 else if k == 17 then 0x284f646f20
  else if k == 18 then 0x7669727475616c20 else if k == 19 then 0x626f617264000000
  else if k == 20 then 0x300000004 else if k == 21 then 0x3000000001
  -- `chosen`.
  else if k == 22 then 0x163686f73 else if k == 23 then 0x656e000000000003
  else if k == 24 then 0x800000044 else if k == 25 then 0x0 else if k == 26 then 0x300000008
  else if k == 27 then 0x5800000000 else if k == 28 then 0x3 else if k == 29 then 0x6c
  else if k == 30 then 0x2
  -- `memory`.
  else if k == 31 then 0x16d656d6f else if k == 32 then 0x7279403430303030
  else if k == 33 then 0x3030300000000003 else if k == 34 then 0x700000078
  else if k == 35 then 0x6d656d6f72790000 else if k == 36 then 0x300000010
  else if k == 37 then 0x8400000000 else if k == 38 then 0x4000000000000000 else if k == 39 then 0x2
  -- `cpus`.
  else if k == 40 then 0x163707573 else if k == 41 then 0x3 else if k == 42 then 0x400000000
  else if k == 43 then 0x100000003 else if k == 44 then 0x400000010
  -- A processor, from the second word on.
  else if k == 45 then 0x1 else if k == 46 then 0x6370754000000000 else if k == 47 then 0x300000004
  else if k == 48 then 0x7863707500 else if k == 49 then 0x30000000f
  else if k == 50 then 0x1c61726d2c else if k == 51 then 0x636f727465782d61
  else if k == 52 then 0x3736000000000003 else if k == 53 then 0x400000084 else if k == 54 then 0x3
  else if k == 55 then 0x500000088 else if k == 56 then 0x7073636900000000
  -- The end of `cpus`, then `psci`.
  else if k == 57 then 0x200000002 else if k == 58 then 0x170736369 else if k == 59 then 0x3
  else if k == 60 then 0x1a0000001c else if k == 61 then 0x61726d2c70736369
  else if k == 62 then 0x2d312e300061726d else if k == 63 then 0x2c707363692d302e
  else if k == 64 then 0x3200000000000003 else if k == 65 then 0x400000098
  else 0x6876630000000002

/-- `template` from the interrupt controller to the console. -/
@[inline] def templateRest (k : UInt64) : UInt64 :=
  -- The interrupt controller.
  if k == 67 then 0x1696e7465 else if k == 68 then 0x72727570742d636f
  else if k == 69 then 0x6e74726f6c6c6572 else if k == 70 then 0x4038303030303030
  else if k == 71 then 0x3 else if k == 72 then 0xc0000001c else if k == 73 then 0x61726d2c6769632d
  else if k == 74 then 0x3430300000000003 else if k == 75 then 0x4000000a0
  else if k == 76 then 0x300000003 else if k == 77 then 0xb4 else if k == 78 then 0x300000020
  else if k == 79 then 0x8400000000 else if k == 80 then 0x800000000000000
  else if k == 81 then 0x100000000000 else if k == 82 then 0x801000000000000
  else if k == 83 then 0x200000000003 else if k == 84 then 0x4000000cc
  else if k == 85 then 0x100000002
  -- The timer.
  else if k == 86 then 0x174696d65 else if k == 87 then 0x7200000000000003
  else if k == 88 then 0x100000001c else if k == 89 then 0x61726d2c61726d76
  else if k == 90 then 0x382d74696d657200 else if k == 91 then 0x300000030
  else if k == 92 then 0xd400000001 else if k == 93 then 0xd0000ff04
  else if k == 94 then 0x10000000e else if k == 95 then 0xff0400000001
  else if k == 96 then 0xb0000ff04 else if k == 97 then 0x10000000a
  else if k == 98 then 0xff0400000003 else if k == 99 then 0xe0
  -- The end of `timer`, then the console, from the second word on.
  else if k == 100 then 0x200000001 else if k == 101 then 0x73657269616c4039
  else if k == 102 then 0x3030303030300000 else if k == 103 then 0x300000018
  else if k == 104 then 0x1c61726d2c else if k == 105 then 0x706c303131006172
  else if k == 106 then 0x6d2c7072696d6563 else if k == 107 then 0x656c6c0000000003
  else if k == 108 then 0x1000000084 else if k == 109 then 0x9000000 else if k == 110 then 0x1000
  else if k == 111 then 0x30000000c else if k == 112 then 0xd400000000 else 0x4

/-- `template` from the console's end on. -/
@[inline] def templateEnd (k : UInt64) : UInt64 :=
  -- The console's end, then `reserved-memory` from the second word on.
  if k == 114 then 0x200000001 else if k == 115 then 0x7265736572766564
  else if k == 116 then 0x2d6d656d6f727900 else if k == 117 then 0x300000004
  else if k == 118 then 0x2 else if k == 119 then 0x300000004 else if k == 120 then 0x1000000002
  else if k == 121 then 0x300000000 else if k == 122 then 0xec00000001
  else if k == 123 then 0x7265737472696374 else if k == 124 then 0x65642d646d612d70
  else if k == 125 then 0x6f6f6c4034303030 else if k == 126 then 0x3030303000000000
  else if k == 127 then 0x300000014 else if k == 128 then 0x1c72657374
  else if k == 129 then 0x7269637465642d64 else if k == 130 then 0x6d612d706f6f6c00
  else if k == 131 then 0x300000010 else if k == 132 then 0x8400000000
  else if k == 133 then 0x4000000000000000 else if k == 134 then 0x80000000000003
  else if k == 135 then 0x4000000cc
  -- The end of `reserved-memory`, then the disk.
  else if k == 136 then 0x200000002 else if k == 137 then 0x200000001
  else if k == 138 then 0x76697274696f5f6d else if k == 139 then 0x6d696f4061303030
  else if k == 140 then 0x3030300000000003 else if k == 141 then 0xc0000001c
  else if k == 142 then 0x76697274696f2c6d else if k == 143 then 0x6d696f0000000003
  else if k == 144 then 0x1000000084 else if k == 145 then 0xa000000 else if k == 146 then 0x1000
  else if k == 147 then 0x30000000c else if k == 148 then 0xd400000000
  else if k == 149 then 0x100000004 else if k == 150 then 0x300000000
  else if k == 151 then 0xf400000003 else if k == 152 then 0x400000104
  -- The disk's end, then the root's.
  else if k == 153 then 0x200000002 else if k == 154 then 0x200000009
  -- The strings block, that ends with the names only a disk's nodes have.
  else if k == 155 then 0x2361646472657373 else if k == 156 then 0x2d63656c6c730000
  else if k == 157 then 0x2373697a652d6365 else if k == 158 then 0x6c6c7300636f6d70
  else if k == 159 then 0x617469626c650000 else if k == 160 then 0x6d6f64656c000000
  else if k == 161 then 0x696e746572727570 else if k == 162 then 0x742d706172656e74
  else if k == 163 then 0x6c696e75 else if k == 164 then 0x782c696e69747264
  else if k == 165 then 0x2d73746172740000 else if k == 166 then 0x6c696e75782c696e
  else if k == 167 then 0x697472642d656e64 else if k == 168 then 0x626f6f74
  else if k == 169 then 0x6172677300000000 else if k == 170 then 0x6465766963655f74
  else if k == 171 then 0x7970650072656700 else if k == 172 then 0x656e61626c652d6d
  else if k == 173 then 0x6574686f64000000 else if k == 174 then 0x6d6574686f640000
  else if k == 175 then 0x23696e7465727275 else if k == 176 then 0x70742d63656c6c73
  else if k == 177 then 0x696e7465 else if k == 178 then 0x72727570742d636f
  else if k == 179 then 0x6e74726f6c6c6572 else if k == 180 then 0x7068616e
  else if k == 181 then 0x646c6500696e7465 else if k == 182 then 0x7272757074730000
  else if k == 183 then 0x616c776179732d6f else if k == 184 then 0x6e00000072616e67
  else if k == 185 then 0x65730000646d612d else if k == 186 then 0x636f686572656e74
  else if k == 187 then 0x6d656d6f else if k == 188 then 0x72792d726567696f
  else 0x6e00000000000000

/-- Words `2 * k` and `2 * k + 1` of the template, the first in the high half,
with 0 for what differs between guests.  The compiler makes tables of it. -/
@[inline] def template (k : UInt64) : UInt64 :=
  if k < 67 then templateStart k else if k < 114 then templateRest k else templateEnd k

/-- Word `k` of the template, filled in for a guest.  `size` is the tree's length
in words, `names` how many of them the names of properties take, and `i`
the processor whose node the word is in. -/
@[inline] def fill (k size names i text ram start stop : UInt64) : UInt64 :=
  if k == 1 then 4 * size
  else if k == 3 then 4 * (size - names)
  else if k == 8 then 4 * names
  else if k == 9 then 4 * (size - (14 + names))
  else if k == 50 then start >>> 32
  else if k == 51 then start % 0x100000000
  else if k == 55 then stop >>> 32
  else if k == 56 then stop % 0x100000000
  else if k == 58 then text + 1
  else if k == 77 then ram >>> 32
  else if k == 78 then ram % 0x100000000
  -- The digit in the processor's name, and its number.
  else if k == 93 then (48 + i) <<< 24
  else if k == 108 then i
  else if k % 2 == 0 then template (k / 2) >>> 32
  else template (k / 2) % 0x100000000

/-- Word `n` of the tree.  From `2 ^ 32` the answer means a word of the command
line and the zeros after it, counted from there. -/
@[export odo_core_device_tree_word]
def word (n processors text ram start stop console disk : UInt64) : UInt64 :=
  let texts := text / 4 + 1
  if n - 60 < texts then 0x100000000 + (n - 60)
  else
    -- Where the word would be if the command line had one.
    let j := if n < 60 then n else n - texts + 1
    let i := (j - 91) / 24
    let k :=
      if i < processors then 91 + (j - 91) % 24
      else if j < 91 then j
      else
        let k := j - 24 * (processors - 1)
        let k := if console == 0 && 201 ≤ k then k + 28 else k
        if disk == 0 && 229 ≤ k then k + 79 else k
    fill k (178 + texts + 24 * processors + consoleWords console + diskWords disk + nameWords disk)
      (nameWords disk) i text ram start stop

end Odo.Core.DeviceTree
