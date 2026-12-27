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

The trees of all guests are one template of 569 words, that of a guest with one
processor, a command line of one word and every device, in which:

* word 60 is the command line's, and there are as many as it needs;
* words 91 to 114 are a processor's node, repeated for each;
* words 201 to 497 are the nodes that only some guests have, each left out for a guest
  without it: the console (201), the node around the pools (229 and 332), the pools of the disk
  (245), the network device (274) and the window (303), the disk (333), the screen (366), the
  keyboard and the pointer (399), and the network device (465);
* the last 10 are the names that only the virtio devices' nodes have, left out for a guest
  that has none;
* a few words hold what differs between guests.

A guest has a window if its pool has a size.

`Odo.Refinement.DeviceTree` proves that the words are those of the
specification's tree for every guest that `length` and `fits` accept.
-/

namespace Odo.Core.DeviceTree

/-- How many words nodes take in a tree: none if the guest does not have them, which is 0. -/
@[inline] def part (has words : UInt64) : UInt64 := if has == 0 then 0 else words

/-- Whether there are pools, for a disk, a network device or a window: 0 if not. -/
@[inline] def pools (disk network window : UInt64) : UInt64 :=
  if disk == 0 then if network == 0 then window else 1 else 1

/-- How many words the nodes that only some guests have take in a tree. -/
@[inline] def someWords (console disk network window hears : UInt64) : UInt64 :=
  part console 28 + part (pools disk network window) 17 + part disk 62 + part network 62 +
    part window 62 + part hears 66

/-- How many words the names of a tree's properties take. -/
@[inline] def nameWords (disk network window : UInt64) : UInt64 :=
  59 + part (pools disk network window) 10

/-- How many bytes the tree has for this many processors and bytes of command
line, with a console, a disk, a network device, a window, and a keyboard and a pointer unless
those are 0, or 0 if a guest cannot have so many processors or bytes. -/
@[export odo_core_device_tree_length]
def length (processors text console disk network window hears : UInt64) : UInt64 :=
  if processors - 1 < 8 && text < 2048 then
    4 * (179 + text / 4 + 24 * processors + someWords console disk network window hears +
      nameWords disk network window)
  else 0

/-- 1 if RAM of this size, from 1 GiB, is whole pages within a guest's addresses
and holds the initial file system from `start` to `stop`, beyond the pools if there are any, the
window's pool is whole 2 MiB and at most 1 GiB, and only a guest with a window hears. -/
@[export odo_core_device_tree_fits]
def fits (ram start stop disk network window hears : UInt64) : UInt64 :=
  if ram != 0 && ram % 0x1000 == 0 && ram ≤ 0x7fc0000000 &&
    window % 0x200000 == 0 && window ≤ 0x40000000 && (hears == 0 || window != 0) &&
    (if pools disk network window == 0 then 0x40000000 else 0x40a00000 + window) ≤ start &&
    start ≤ stop && stop ≤ 0x40000000 + ram then 1 else 0

/-- `template` as far as `psci`. -/
@[inline] def templateStart (k : UInt64) : UInt64 :=
  -- The header, and no memory reserved.
  if k == 0 then 0xd00dfeed00000000 else if k == 1 then 0x3800000000
  else if k == 2 then 0x2800000011 else if k == 3 then 0x1000000000
  else if k == 4 then 0xec00000000 else if k == 5 then 0x0 else if k == 6 then 0x0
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
  else if k == 37 then 0x8400000000 else if k == 38 then 0x4000000000000000
  else if k == 39 then 0x2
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
  else if k == 64 then 0x3200000000000003 else if k == 65 then 0x400000098 else 0x6876630000000002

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

/-- `template` from the console's end to the end of the pools. -/
@[inline] def templatePools (k : UInt64) : UInt64 :=
  -- The console's end, then `reserved-memory` from the second word on.
  if k == 114 then 0x200000001 else if k == 115 then 0x7265736572766564
  else if k == 116 then 0x2d6d656d6f727900 else if k == 117 then 0x300000004
  else if k == 118 then 0x2 else if k == 119 then 0x300000004 else if k == 120 then 0x1000000002
  else if k == 121 then 0x300000000
  -- The disk's pool, from the second word on.
  else if k == 122 then 0xec00000001 else if k == 123 then 0x7265737472696374
  else if k == 124 then 0x65642d646d612d70 else if k == 125 then 0x6f6f6c4034303030
  else if k == 126 then 0x3030303000000000 else if k == 127 then 0x300000014
  else if k == 128 then 0x1c72657374 else if k == 129 then 0x7269637465642d64
  else if k == 130 then 0x6d612d706f6f6c00 else if k == 131 then 0x300000010
  else if k == 132 then 0x8400000000 else if k == 133 then 0x4000000000000000
  else if k == 134 then 0x80000000000003 else if k == 135 then 0x4000000cc
  else if k == 136 then 0x200000002
  -- The network device's pool.
  else if k == 137 then 0x172657374 else if k == 138 then 0x7269637465642d64
  else if k == 139 then 0x6d612d706f6f6c40 else if k == 140 then 0x3430383030303030
  else if k == 141 then 0x3 else if k == 142 then 0x140000001c
  else if k == 143 then 0x7265737472696374 else if k == 144 then 0x65642d646d612d70
  else if k == 145 then 0x6f6f6c0000000003 else if k == 146 then 0x1000000084
  else if k == 147 then 0x40800000 else if k == 148 then 0x200000 else if k == 149 then 0x300000004
  else if k == 150 then 0xcc00000004
  -- The network device's pool's end, then the window's.
  else if k == 151 then 0x200000001 else if k == 152 then 0x7265737472696374
  else if k == 153 then 0x65642d646d612d70 else if k == 154 then 0x6f6f6c4034306130
  else if k == 155 then 0x3030303000000000 else if k == 156 then 0x300000014
  else if k == 157 then 0x1c72657374 else if k == 158 then 0x7269637465642d64
  else if k == 159 then 0x6d612d706f6f6c00 else if k == 160 then 0x300000010
  else if k == 161 then 0x8400000000 else if k == 162 then 0x40a0000000000000
  else if k == 163 then 0x3 else if k == 164 then 0x4000000cc else 0x300000002

/-- `template` from the disk to the pointer. -/
@[inline] def templateDevices (k : UInt64) : UInt64 :=
  -- The end of `reserved-memory`, then the disk from the next word on.
  if k == 166 then 0x200000001 else if k == 167 then 0x76697274696f5f6d
  else if k == 168 then 0x6d696f4061303030 else if k == 169 then 0x3030300000000003
  else if k == 170 then 0xc0000001c else if k == 171 then 0x76697274696f2c6d
  else if k == 172 then 0x6d696f0000000003 else if k == 173 then 0x1000000084
  else if k == 174 then 0xa000000 else if k == 175 then 0x1000 else if k == 176 then 0x30000000c
  else if k == 177 then 0xd400000000 else if k == 178 then 0x100000004
  else if k == 179 then 0x300000000 else if k == 180 then 0xf400000003
  else if k == 181 then 0x400000104 else if k == 182 then 0x200000002
  -- The screen.
  else if k == 183 then 0x176697274 else if k == 184 then 0x696f5f6d6d696f40
  else if k == 185 then 0x6130303130303000 else if k == 186 then 0x30000000c
  else if k == 187 then 0x1c76697274 else if k == 188 then 0x696f2c6d6d696f00
  else if k == 189 then 0x300000010 else if k == 190 then 0x8400000000
  else if k == 191 then 0xa00100000000000 else if k == 192 then 0x100000000003
  else if k == 193 then 0xc000000d4 else if k == 194 then 0x2 else if k == 195 then 0x400000003
  else if k == 196 then 0xf4 else if k == 197 then 0x300000004 else if k == 198 then 0x10400000003
  -- The screen's end, then the keyboard.
  else if k == 199 then 0x200000001 else if k == 200 then 0x76697274696f5f6d
  else if k == 201 then 0x6d696f4061303032 else if k == 202 then 0x3030300000000003
  else if k == 203 then 0xc0000001c else if k == 204 then 0x76697274696f2c6d
  else if k == 205 then 0x6d696f0000000003 else if k == 206 then 0x1000000084
  else if k == 207 then 0xa002000 else if k == 208 then 0x1000 else if k == 209 then 0x30000000c
  else if k == 210 then 0xd400000000 else if k == 211 then 0x300000004
  else if k == 212 then 0x300000000 else if k == 213 then 0xf400000003
  else if k == 214 then 0x400000104 else 0x300000002

/-- `template` from the pointer on. -/
@[inline] def templateEnd (k : UInt64) : UInt64 :=
  -- The pointer.
  if k == 216 then 0x176697274 else if k == 217 then 0x696f5f6d6d696f40
  else if k == 218 then 0x6130303330303000 else if k == 219 then 0x30000000c
  else if k == 220 then 0x1c76697274 else if k == 221 then 0x696f2c6d6d696f00
  else if k == 222 then 0x300000010 else if k == 223 then 0x8400000000
  else if k == 224 then 0xa00300000000000 else if k == 225 then 0x100000000003
  else if k == 226 then 0xc000000d4 else if k == 227 then 0x4 else if k == 228 then 0x400000003
  else if k == 229 then 0xf4 else if k == 230 then 0x300000004 else if k == 231 then 0x10400000003
  -- The pointer's end, then the network device.
  else if k == 232 then 0x200000001 else if k == 233 then 0x76697274696f5f6d
  else if k == 234 then 0x6d696f4061303034 else if k == 235 then 0x3030300000000003
  else if k == 236 then 0xc0000001c else if k == 237 then 0x76697274696f2c6d
  else if k == 238 then 0x6d696f0000000003 else if k == 239 then 0x1000000084
  else if k == 240 then 0xa004000 else if k == 241 then 0x1000 else if k == 242 then 0x30000000c
  else if k == 243 then 0xd400000000 else if k == 244 then 0x500000004
  else if k == 245 then 0x300000000 else if k == 246 then 0xf400000003
  else if k == 247 then 0x400000104 else if k == 248 then 0x400000002
  -- The root's end.
  else if k == 249 then 0x200000009
  -- The strings block, that ends with the names only a virtio device's nodes have.
  else if k == 250 then 0x2361646472657373 else if k == 251 then 0x2d63656c6c730000
  else if k == 252 then 0x2373697a652d6365 else if k == 253 then 0x6c6c7300636f6d70
  else if k == 254 then 0x617469626c650000 else if k == 255 then 0x6d6f64656c000000
  else if k == 256 then 0x696e746572727570 else if k == 257 then 0x742d706172656e74
  else if k == 258 then 0x6c696e75 else if k == 259 then 0x782c696e69747264
  else if k == 260 then 0x2d73746172740000 else if k == 261 then 0x6c696e75782c696e
  else if k == 262 then 0x697472642d656e64 else if k == 263 then 0x626f6f74
  else if k == 264 then 0x6172677300000000 else if k == 265 then 0x6465766963655f74
  else if k == 266 then 0x7970650072656700 else if k == 267 then 0x656e61626c652d6d
  else if k == 268 then 0x6574686f64000000 else if k == 269 then 0x6d6574686f640000
  else if k == 270 then 0x23696e7465727275 else if k == 271 then 0x70742d63656c6c73
  else if k == 272 then 0x696e7465 else if k == 273 then 0x72727570742d636f
  else if k == 274 then 0x6e74726f6c6c6572 else if k == 275 then 0x7068616e
  else if k == 276 then 0x646c6500696e7465 else if k == 277 then 0x7272757074730000
  else if k == 278 then 0x616c776179732d6f else if k == 279 then 0x6e00000072616e67
  else if k == 280 then 0x65730000646d612d else if k == 281 then 0x636f686572656e74
  else if k == 282 then 0x6d656d6f else if k == 283 then 0x72792d726567696f else 0x6e00000000000000

/-- Words `2 * k` and `2 * k + 1` of the template, the first in the high half,
with 0 for what differs between guests.  The compiler makes tables of it. -/
@[inline] def template (k : UInt64) : UInt64 :=
  if k < 67 then templateStart k else if k < 114 then templateRest k
  else if k < 166 then templatePools k else if k < 216 then templateDevices k else templateEnd k

/-- Word `k` of the template, filled in for a guest.  `size` is the tree's length
in words, `names` how many of them the names of properties take, and `i`
the processor whose node the word is in. -/
@[inline] def fill (k size names i text ram start stop window : UInt64) : UInt64 :=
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
  -- The size of the window's pool, whose high half is 0.
  else if k == 326 then window % 0x100000000
  else if k % 2 == 0 then template (k / 2) >>> 32
  else template (k / 2) % 0x100000000

/-- Leaves out the nodes from word `start` of the template on, `words` of them, if the guest
does not `have` them. -/
@[inline] def skip (has start words k : UInt64) : UInt64 :=
  if has == 0 && start ≤ k then k + words else k

/-- The word of the template that is at `k` in the tree of a guest with one processor and a
command line of one word. -/
@[inline] def spot (console disk network window hears k : UInt64) : UInt64 :=
  let k := skip console 201 28 k
  let k := skip (pools disk network window) 229 16 k
  let k := skip disk 245 29 k
  let k := skip network 274 29 k
  let k := skip window 303 29 k
  let k := skip (pools disk network window) 332 1 k
  let k := skip disk 333 33 k
  let k := skip window 366 33 k
  let k := skip hears 399 66 k
  skip network 465 33 k

/-- Word `n` of the tree.  From `2 ^ 32` the answer means a word of the command
line and the zeros after it, counted from there. -/
@[export odo_core_device_tree_word]
def word (n processors text ram start stop console disk network window hears : UInt64) :
    UInt64 :=
  let texts := text / 4 + 1
  if n - 60 < texts then 0x100000000 + (n - 60)
  else
    -- Where the word would be if the command line had one.
    let j := if n < 60 then n else n - texts + 1
    let i := (j - 91) / 24
    let k :=
      if i < processors then 91 + (j - 91) % 24
      else if j < 91 then j
      else spot console disk network window hears (j - 24 * (processors - 1))
    let names := nameWords disk network window
    fill k
      (178 + texts + 24 * processors + someWords console disk network window hears + names)
      names i text ram start stop window

end Odo.Core.DeviceTree
