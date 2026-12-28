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

The trees of all guests are one template of 628 words, that of a guest with one
processor, a command line of one word and every device, in which:

* word 60 is the command line's, and there are as many as it needs;
* words 61 to 67 say that the console is where to write, and are left out for a guest without
  one;
* words 98 to 121 are a processor's node, repeated for each;
* words 208 to 540 are the nodes that only some guests have, each left out for a guest
  without it: the console and its clock (208), the node around the pools (272 and 375), the
  pools of the disk (288), the network device (317) and the window (346), the disk (376), the
  screen (409), the keyboard and the pointer (442), and the network device (508);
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
  part console 71 + part (pools disk network window) 17 + part disk 62 + part network 62 +
    part window 62 + part hears 66

/-- How many bytes the tree has for this many processors and bytes of command
line, with a console, a disk, a network device, a window, and a keyboard and a pointer unless
those are 0, or 0 if a guest cannot have so many processors or bytes. -/
@[export odo_core_device_tree_length]
def length (processors text console disk network window hears : UInt64) : UInt64 :=
  if processors - 1 < 8 && text < 2048 then
    4 * (264 + text / 4 + 24 * processors + someWords console disk network window hears)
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
  else if k == 4 then 0x15400000000 else if k == 5 then 0x0 else if k == 6 then 0x0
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
  else if k == 30 then 0x3 else if k == 31 then 0x1000000114 else if k == 32 then 0x2f73657269616c40
  else if k == 33 then 0x3930303030303000 else if k == 34 then 0x200000001
  -- `memory`, from the second word on.
  else if k == 35 then 0x6d656d6f72794034 else if k == 36 then 0x3030303030303000
  else if k == 37 then 0x300000007 else if k == 38 then 0x786d656d6f
  else if k == 39 then 0x7279000000000003 else if k == 40 then 0x1000000084
  else if k == 41 then 0x40000000 else if k == 42 then 0x0 else if k == 43 then 0x200000001
  -- `cpus`, from the second word on.
  else if k == 44 then 0x6370757300000000 else if k == 45 then 0x300000004 else if k == 46 then 0x1
  else if k == 47 then 0x300000004 else if k == 48 then 0x1000000000
  -- A processor.
  else if k == 49 then 0x163707540 else if k == 50 then 0x3 else if k == 51 then 0x400000078
  else if k == 52 then 0x6370750000000003 else if k == 53 then 0xf0000001c
  else if k == 54 then 0x61726d2c636f7274 else if k == 55 then 0x65782d6137360000
  else if k == 56 then 0x300000004 else if k == 57 then 0x8400000000
  else if k == 58 then 0x300000005 else if k == 59 then 0x8870736369 else if k == 60 then 0x2
  -- The end of `cpus`.
  else if k == 61 then 0x200000001
  -- `psci`, from the second word on.
  else if k == 62 then 0x7073636900000000 else if k == 63 then 0x30000001a
  else if k == 64 then 0x1c61726d2c else if k == 65 then 0x707363692d312e30
  else if k == 66 then 0x61726d2c707363 else if k == 67 then 0x692d302e32000000
  else if k == 68 then 0x300000004 else 0x9868766300

/-- `template` from the interrupt controller to the timer. -/
@[inline] def templateRest (k : UInt64) : UInt64 :=
  if k == 70 then 0x200000001
  -- The interrupt controller, from the second word on.
  else if k == 71 then 0x696e746572727570 else if k == 72 then 0x742d636f6e74726f
  else if k == 73 then 0x6c6c657240383030 else if k == 74 then 0x3030303000000000
  else if k == 75 then 0x30000000c else if k == 76 then 0x1c61726d2c
  else if k == 77 then 0x6769632d34303000 else if k == 78 then 0x300000004
  else if k == 79 then 0xa000000003 else if k == 80 then 0x300000000
  else if k == 81 then 0xb400000003 else if k == 82 then 0x2000000084 else if k == 83 then 0x8000000
  else if k == 84 then 0x1000 else if k == 85 then 0x8010000 else if k == 86 then 0x2000
  else if k == 87 then 0x300000004 else if k == 88 then 0xcc00000001
  else if k == 89 then 0x200000001
  -- The timer, from the second word on.
  else if k == 90 then 0x74696d6572000000 else if k == 91 then 0x300000010
  else if k == 92 then 0x1c61726d2c else if k == 93 then 0x61726d76382d7469
  else if k == 94 then 0x6d65720000000003 else if k == 95 then 0x30000000d4
  else if k == 96 then 0x10000000d else if k == 97 then 0xff0400000001
  else if k == 98 then 0xe0000ff04 else if k == 99 then 0x10000000b
  else if k == 100 then 0xff0400000001 else if k == 101 then 0xa0000ff04
  else if k == 102 then 0x300000000 else 0xe000000002

/-- `template` from the console to its clock. -/
@[inline] def templateConsole (k : UInt64) : UInt64 :=
  -- The console.
  if k == 104 then 0x173657269 else if k == 105 then 0x616c403930303030
  else if k == 106 then 0x3030000000000003 else if k == 107 then 0x180000001c
  else if k == 108 then 0x61726d2c706c3031 else if k == 109 then 0x310061726d2c7072
  else if k == 110 then 0x696d6563656c6c00 else if k == 111 then 0x300000010
  else if k == 112 then 0x8400000000 else if k == 113 then 0x900000000000000
  else if k == 114 then 0x100000000003 else if k == 115 then 0xc000000d4 else if k == 116 then 0x0
  else if k == 117 then 0x400000003 else if k == 118 then 0x800000140
  else if k == 119 then 0x500000005 else if k == 120 then 0x300000011
  else if k == 121 then 0x14875617274 else if k == 122 then 0x636c6b006170625f
  else if k == 123 then 0x70636c6b00000000 else if k == 124 then 0x200000001
  -- Its clock, from the second word on.
  else if k == 125 then 0x756172742d636c6f else if k == 126 then 0x636b000000000003
  else if k == 127 then 0xc0000001c else if k == 128 then 0x66697865642d636c
  else if k == 129 then 0x6f636b0000000003 else if k == 130 then 0x400000120
  else if k == 131 then 0x3 else if k == 132 then 0x400000130
  else if k == 133 then 0x16e360000000003 else if k == 134 then 0x4000000cc else 0x500000002

/-- `template` from `reserved-memory` to its end. -/
@[inline] def templatePools (k : UInt64) : UInt64 :=
  -- `reserved-memory`.
  if k == 136 then 0x172657365 else if k == 137 then 0x727665642d6d656d
  else if k == 138 then 0x6f72790000000003 else if k == 139 then 0x400000000
  else if k == 140 then 0x200000003 else if k == 141 then 0x400000010
  else if k == 142 then 0x200000003 else if k == 143 then 0xec
  -- The disk's pool.
  else if k == 144 then 0x172657374 else if k == 145 then 0x7269637465642d64
  else if k == 146 then 0x6d612d706f6f6c40 else if k == 147 then 0x3430303030303030
  else if k == 148 then 0x3 else if k == 149 then 0x140000001c
  else if k == 150 then 0x7265737472696374 else if k == 151 then 0x65642d646d612d70
  else if k == 152 then 0x6f6f6c0000000003 else if k == 153 then 0x1000000084
  else if k == 154 then 0x40000000 else if k == 155 then 0x800000 else if k == 156 then 0x300000004
  else if k == 157 then 0xcc00000002 else if k == 158 then 0x200000001
  -- The network device's pool, from the second word on.
  else if k == 159 then 0x7265737472696374 else if k == 160 then 0x65642d646d612d70
  else if k == 161 then 0x6f6f6c4034303830 else if k == 162 then 0x3030303000000000
  else if k == 163 then 0x300000014 else if k == 164 then 0x1c72657374
  else if k == 165 then 0x7269637465642d64 else if k == 166 then 0x6d612d706f6f6c00
  else if k == 167 then 0x300000010 else if k == 168 then 0x8400000000
  else if k == 169 then 0x4080000000000000 else if k == 170 then 0x20000000000003
  else if k == 171 then 0x4000000cc else if k == 172 then 0x400000002
  -- The window's pool.
  else if k == 173 then 0x172657374 else if k == 174 then 0x7269637465642d64
  else if k == 175 then 0x6d612d706f6f6c40 else if k == 176 then 0x3430613030303030
  else if k == 177 then 0x3 else if k == 178 then 0x140000001c
  else if k == 179 then 0x7265737472696374 else if k == 180 then 0x65642d646d612d70
  else if k == 181 then 0x6f6f6c0000000003 else if k == 182 then 0x1000000084
  else if k == 183 then 0x40a00000 else if k == 184 then 0x0 else if k == 185 then 0x300000004
  else if k == 186 then 0xcc00000003 else 0x200000002

/-- `template` from the disk to the pointer. -/
@[inline] def templateDevices (k : UInt64) : UInt64 :=
  -- The disk.
  if k == 188 then 0x176697274 else if k == 189 then 0x696f5f6d6d696f40
  else if k == 190 then 0x6130303030303000 else if k == 191 then 0x30000000c
  else if k == 192 then 0x1c76697274 else if k == 193 then 0x696f2c6d6d696f00
  else if k == 194 then 0x300000010 else if k == 195 then 0x8400000000
  else if k == 196 then 0xa00000000000000 else if k == 197 then 0x100000000003
  else if k == 198 then 0xc000000d4 else if k == 199 then 0x1 else if k == 200 then 0x400000003
  else if k == 201 then 0xf4 else if k == 202 then 0x300000004 else if k == 203 then 0x10400000002
  else if k == 204 then 0x200000001
  -- The screen, from the second word on.
  else if k == 205 then 0x76697274696f5f6d else if k == 206 then 0x6d696f4061303031
  else if k == 207 then 0x3030300000000003 else if k == 208 then 0xc0000001c
  else if k == 209 then 0x76697274696f2c6d else if k == 210 then 0x6d696f0000000003
  else if k == 211 then 0x1000000084 else if k == 212 then 0xa001000 else if k == 213 then 0x1000
  else if k == 214 then 0x30000000c else if k == 215 then 0xd400000000
  else if k == 216 then 0x200000004 else if k == 217 then 0x300000000
  else if k == 218 then 0xf400000003 else if k == 219 then 0x400000104
  else if k == 220 then 0x300000002
  -- The keyboard.
  else if k == 221 then 0x176697274 else if k == 222 then 0x696f5f6d6d696f40
  else if k == 223 then 0x6130303230303000 else if k == 224 then 0x30000000c
  else if k == 225 then 0x1c76697274 else if k == 226 then 0x696f2c6d6d696f00
  else if k == 227 then 0x300000010 else if k == 228 then 0x8400000000
  else if k == 229 then 0xa00200000000000 else if k == 230 then 0x100000000003
  else if k == 231 then 0xc000000d4 else if k == 232 then 0x3 else if k == 233 then 0x400000003
  else if k == 234 then 0xf4 else if k == 235 then 0x300000004 else if k == 236 then 0x10400000003
  else if k == 237 then 0x200000001
  -- The pointer, from the second word on.
  else if k == 238 then 0x76697274696f5f6d else if k == 239 then 0x6d696f4061303033
  else if k == 240 then 0x3030300000000003 else if k == 241 then 0xc0000001c
  else if k == 242 then 0x76697274696f2c6d else if k == 243 then 0x6d696f0000000003
  else if k == 244 then 0x1000000084 else if k == 245 then 0xa003000 else if k == 246 then 0x1000
  else if k == 247 then 0x30000000c else if k == 248 then 0xd400000000
  else if k == 249 then 0x400000004 else if k == 250 then 0x300000000
  else if k == 251 then 0xf400000003 else if k == 252 then 0x400000104 else 0x300000002

/-- `template` from the network device on. -/
@[inline] def templateEnd (k : UInt64) : UInt64 :=
  -- The network device.
  if k == 254 then 0x176697274 else if k == 255 then 0x696f5f6d6d696f40
  else if k == 256 then 0x6130303430303000 else if k == 257 then 0x30000000c
  else if k == 258 then 0x1c76697274 else if k == 259 then 0x696f2c6d6d696f00
  else if k == 260 then 0x300000010 else if k == 261 then 0x8400000000
  else if k == 262 then 0xa00400000000000 else if k == 263 then 0x100000000003
  else if k == 264 then 0xc000000d4 else if k == 265 then 0x5 else if k == 266 then 0x400000003
  else if k == 267 then 0xf4 else if k == 268 then 0x300000004 else if k == 269 then 0x10400000004
  else if k == 270 then 0x200000002
  -- The end, from the second word on.
  else if k == 271 then 0x923616464
  -- The strings block, from the second word on.
  else if k == 272 then 0x726573732d63656c else if k == 273 then 0x6c7300002373697a
  else if k == 274 then 0x652d63656c6c7300 else if k == 275 then 0x636f6d7061746962
  else if k == 276 then 0x6c6500006d6f6465 else if k == 277 then 0x6c000000696e7465
  else if k == 278 then 0x72727570742d7061 else if k == 279 then 0x72656e7400000000
  else if k == 280 then 0x6c696e75782c696e else if k == 281 then 0x697472642d737461
  else if k == 282 then 0x727400006c696e75 else if k == 283 then 0x782c696e69747264
  else if k == 284 then 0x2d656e6400000000 else if k == 285 then 0x626f6f7461726773
  else if k == 286 then 0x64657669 else if k == 287 then 0x63655f7479706500
  else if k == 288 then 0x72656700656e6162 else if k == 289 then 0x6c652d6d6574686f
  else if k == 290 then 0x640000006d657468 else if k == 291 then 0x6f64000023696e74
  else if k == 292 then 0x6572727570742d63 else if k == 293 then 0x656c6c7300000000
  else if k == 294 then 0x696e746572727570 else if k == 295 then 0x742d636f6e74726f
  else if k == 296 then 0x6c6c657200000000 else if k == 297 then 0x7068616e646c6500
  else if k == 298 then 0x696e746572727570 else if k == 299 then 0x74730000616c7761
  else if k == 300 then 0x79732d6f6e000000 else if k == 301 then 0x72616e6765730000
  else if k == 302 then 0x646d612d636f6865 else if k == 303 then 0x72656e7400000000
  else if k == 304 then 0x6d656d6f72792d72 else if k == 305 then 0x6567696f6e000000
  else if k == 306 then 0x7374646f75742d70 else if k == 307 then 0x6174680023636c6f
  else if k == 308 then 0x636b2d63656c6c73 else if k == 309 then 0x636c6f63
  else if k == 310 then 0x6b2d667265717565 else if k == 311 then 0x6e637900636c6f63
  else if k == 312 then 0x6b730000636c6f63 else 0x6b2d6e616d657300

/-- Words `2 * k` and `2 * k + 1` of the template, the first in the high half,
with 0 for what differs between guests.  The compiler makes tables of it. -/
@[inline] def template (k : UInt64) : UInt64 :=
  if k < 70 then templateStart k else if k < 104 then templateRest k
  else if k < 136 then templateConsole k else if k < 188 then templatePools k
  else if k < 254 then templateDevices k else templateEnd k

/-- Word `k` of the template, filled in for a guest.  `size` is the tree's length
in words, and `i` the processor whose node the word is in. -/
@[inline] def fill (k size i text ram start stop window : UInt64) : UInt64 :=
  if k == 1 then 4 * size
  -- Where the names of properties begin: they are the last 85 words.
  else if k == 3 then 4 * (size - 85)
  else if k == 9 then 4 * (size - 99)
  else if k == 50 then start >>> 32
  else if k == 51 then start % 0x100000000
  else if k == 55 then stop >>> 32
  else if k == 56 then stop % 0x100000000
  else if k == 58 then text + 1
  else if k == 84 then ram >>> 32
  else if k == 85 then ram % 0x100000000
  -- The digit in the processor's name, and its number.
  else if k == 100 then (48 + i) <<< 24
  else if k == 115 then i
  -- The size of the window's pool, whose high half is 0.
  else if k == 369 then window % 0x100000000
  else if k % 2 == 0 then template (k / 2) >>> 32
  else template (k / 2) % 0x100000000

/-- Leaves out what is from word `start` of the template on, `words` of them, if the guest
does not `have` them. -/
@[inline] def skip (has start words k : UInt64) : UInt64 :=
  if has == 0 && start ≤ k then k + words else k

/-- The word of the template that is at `k` in the tree of a guest with one processor and a
command line of one word, if `k` is beyond the processor and counts what `chosen` says of the
console. -/
@[inline] def spot (console disk network window hears k : UInt64) : UInt64 :=
  let k := skip console 208 64 k
  let k := skip (pools disk network window) 272 16 k
  let k := skip disk 288 29 k
  let k := skip network 317 29 k
  let k := skip window 346 29 k
  let k := skip (pools disk network window) 375 1 k
  let k := skip disk 376 33 k
  let k := skip window 409 33 k
  let k := skip hears 442 66 k
  skip network 508 33 k

/-- Word `n` of the tree.  From `2 ^ 32` the answer means a word of the command
line and the zeros after it, counted from there. -/
@[export odo_core_device_tree_word]
def word (n processors text ram start stop console disk network window hears : UInt64) :
    UInt64 :=
  let texts := text / 4 + 1
  if n - 60 < texts then 0x100000000 + (n - 60)
  else
    -- Where the word would be if the command line had one, and the guest a console.
    let j := skip console 61 7 (if n < 60 then n else n - texts + 1)
    let i := (j - 98) / 24
    let k :=
      if i < processors then 98 + (j - 98) % 24
      else if j < 98 then j
      else spot console disk network window hears (j - 24 * (processors - 1))
    fill k (263 + texts + 24 * processors + someWords console disk network window hears)
      i text ram start stop window

end Odo.Core.DeviceTree
