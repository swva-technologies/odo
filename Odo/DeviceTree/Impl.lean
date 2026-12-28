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

What a guest has is one word, `has`, with a bit for each: the development console 1, a disk 2, a
network device 4, a keyboard and a pointer 8, a console that it is typed to at 16, a source of
random numbers 32, and sockets to other guests 64.  It has a window if its pool has a size, and a
common pool if that has one.

The trees of all guests are one template of 981 words, that of a guest with one
processor, a command line of one word, every device, and both a pool for each and a common one,
in which:

* words 10 to 13 are the reservation of the common pool;
* word 64 is the command line's, and there are as many as it needs;
* words 65 to 71 say that the console is where to write, and are left out for a guest without
  one;
* words 102 to 125 are a processor's node, repeated for each;
* words 266 to 859 are the nodes that only some guests have, each left out for a guest
  without it, as `spot` lists them;
* the last five words but one of a device's node belong to the common pool;
* a few words hold what differs between guests.

`Odo.Refinement.DeviceTree` proves that the words are those of the
specification's tree for every guest that `length` and `fits` accept.
-/

namespace Odo.Core.DeviceTree

/-- Whether the guest has the development console: 0 if not. -/
@[inline] def console (has : UInt64) : UInt64 := has &&& 1

/-- Whether it has a disk. -/
@[inline] def disk (has : UInt64) : UInt64 := has &&& 2

/-- Whether it has a network device. -/
@[inline] def network (has : UInt64) : UInt64 := has &&& 4

/-- Whether it hears the keyboard and the pointer. -/
@[inline] def hears (has : UInt64) : UInt64 := has &&& 8

/-- Whether it has a console that it is typed to at. -/
@[inline] def terminal (has : UInt64) : UInt64 := has &&& 16

/-- Whether it has a source of random numbers. -/
@[inline] def entropy (has : UInt64) : UInt64 := has &&& 32

/-- Whether it has sockets to other guests. -/
@[inline] def socket (has : UInt64) : UInt64 := has &&& 64

/-- Whether it has a device beside those of its window. -/
@[inline] def served (has : UInt64) : UInt64 := has &&& 118

/-- How many words nodes take in a tree: none if the guest does not have them, which is 0. -/
@[inline] def part (has words : UInt64) : UInt64 := if has == 0 then 0 else words

/-- Whether there are pools: 0 if not. -/
@[inline] def pools (has window : UInt64) : UInt64 := if served has == 0 then window else 1

/-- `has`, for a guest without a common pool, and 0 for one with it: whether a device has a
pool of its own. -/
@[inline] def own (has common : UInt64) : UInt64 := if common == 0 then has else 0

/-- Whether the guest has both the device and a common pool: 0 if not. -/
@[inline] def both (has common : UInt64) : UInt64 := if has == 0 then 0 else common

/-- How many words one device takes: its node, and its own pool or what names the common one. -/
@[inline] def device (has common : UInt64) : UInt64 :=
  part has 33 + part (own has common) 29 + part (both has common) 5

/-- How many words of a tree only some guests have. -/
@[inline] def someWords (has window common : UInt64) : UInt64 :=
  part (console has) 48 + part (pools has window) 17 + device (disk has) common +
    device (network has) common + device (terminal has) common + device (entropy has) common +
    device (socket has) common + part window 62 + part (hears has) 66 + part common 77

/-- How many bytes the tree has for this many processors and bytes of command
line, with what the guest has, or 0 if a guest cannot have so many processors or bytes. -/
@[export odo_core_device_tree_length]
def length (processors text has window common : UInt64) : UInt64 :=
  if processors - 1 < 8 && text < 2048 then
    4 * (352 + text / 4 + 24 * processors + someWords has window common)
  else 0

/-- 1 if RAM of this size, from 1 GiB, is whole pages within a guest's addresses
and holds the initial file system from `start` to `stop`, beyond the pools if there are any, the
window's pool is whole 2 MiB and at most 1 GiB, only a guest with a window hears, and a common
pool is whole pages, at most 1 GiB, and of a guest with a device and no window. -/
@[export odo_core_device_tree_fits]
def fits (ram start stop has window common : UInt64) : UInt64 :=
  if ram != 0 && ram % 0x1000 == 0 && ram ≤ 0x7fc0000000 &&
    window % 0x200000 == 0 && window ≤ 0x40000000 && (hears has == 0 || window != 0) &&
    common % 0x1000 == 0 && common ≤ 0x40000000 &&
    (common == 0 || (window == 0 && served has != 0)) &&
    (if common != 0 then 0x40000000 + common
      else if pools has window == 0 then 0x40000000 else 0x41000000 + window) ≤ start &&
    start ≤ stop && stop ≤ 0x40000000 + ram then 1 else 0

/-- `template` as far as `psci`. -/
@[inline] def templateStart (k : UInt64) : UInt64 :=
  -- The header.
  if k == 0 then 0xd00dfeed00000000 else if k == 1 then 0x0 else if k == 2 then 0x2800000011
  else if k == 3 then 0x1000000000 else if k == 4 then 0x1dc00000000
  -- The reservation of the common pool, and the end of the reservations.
  else if k == 5 then 0x40000000 else if k == 6 then 0x0 else if k == 7 then 0x0
  else if k == 8 then 0x0
  -- The root.
  else if k == 9 then 0x100000000 else if k == 10 then 0x300000004 else if k == 11 then 0x2
  else if k == 12 then 0x300000004 else if k == 13 then 0x1000000002
  else if k == 14 then 0x300000012 else if k == 15 then 0x1c6f646f2c
  else if k == 16 then 0x7669727475616c2d else if k == 17 then 0x626f617264000000
  else if k == 18 then 0x300000012 else if k == 19 then 0x284f646f20
  else if k == 20 then 0x7669727475616c20 else if k == 21 then 0x626f617264000000
  else if k == 22 then 0x300000004 else if k == 23 then 0x3000000001
  -- `chosen`.
  else if k == 24 then 0x163686f73 else if k == 25 then 0x656e000000000003
  else if k == 26 then 0x800000044 else if k == 27 then 0x0 else if k == 28 then 0x300000008
  else if k == 29 then 0x5800000000 else if k == 30 then 0x3 else if k == 31 then 0x6c
  else if k == 32 then 0x3 else if k == 33 then 0x1000000114 else if k == 34 then 0x2f73657269616c40
  else if k == 35 then 0x3930303030303000 else if k == 36 then 0x200000001
  -- `memory`, from the second word on.
  else if k == 37 then 0x6d656d6f72794034 else if k == 38 then 0x3030303030303000
  else if k == 39 then 0x300000007 else if k == 40 then 0x786d656d6f
  else if k == 41 then 0x7279000000000003 else if k == 42 then 0x1000000084
  else if k == 43 then 0x40000000 else if k == 44 then 0x0 else if k == 45 then 0x200000001
  -- `cpus`, from the second word on.
  else if k == 46 then 0x6370757300000000 else if k == 47 then 0x300000004 else if k == 48 then 0x1
  else if k == 49 then 0x300000004 else if k == 50 then 0x1000000000
  -- A processor.
  else if k == 51 then 0x163707540 else if k == 52 then 0x3 else if k == 53 then 0x400000078
  else if k == 54 then 0x6370750000000003 else if k == 55 then 0xf0000001c
  else if k == 56 then 0x61726d2c636f7274 else if k == 57 then 0x65782d6137360000
  else if k == 58 then 0x300000004 else if k == 59 then 0x8400000000
  else if k == 60 then 0x300000005 else if k == 61 then 0x8870736369 else if k == 62 then 0x2
  -- The end of `cpus`.
  else if k == 63 then 0x200000001
  -- `psci`, from the second word on.
  else if k == 64 then 0x7073636900000000 else if k == 65 then 0x30000001a
  else if k == 66 then 0x1c61726d2c else if k == 67 then 0x707363692d312e30
  else if k == 68 then 0x61726d2c707363 else if k == 69 then 0x692d302e32000000
  else if k == 70 then 0x300000004 else 0x9868766300

/-- `template` from the end of that to the timer. -/
@[inline] def templateRest (k : UInt64) : UInt64 :=
  if k == 72 then 0x200000001
  -- The interrupt controller, from the second word on.
  else if k == 73 then 0x696e746572727570 else if k == 74 then 0x742d636f6e74726f
  else if k == 75 then 0x6c6c657240383030 else if k == 76 then 0x3030303000000000
  else if k == 77 then 0x30000000c else if k == 78 then 0x1c61726d2c
  else if k == 79 then 0x6769632d34303000 else if k == 80 then 0x300000004
  else if k == 81 then 0xa000000003 else if k == 82 then 0x300000000
  else if k == 83 then 0xb400000003 else if k == 84 then 0x2000000084 else if k == 85 then 0x8000000
  else if k == 86 then 0x1000 else if k == 87 then 0x8010000 else if k == 88 then 0x2000
  else if k == 89 then 0x300000004 else if k == 90 then 0xcc00000001
  else if k == 91 then 0x200000001
  -- The timer, from the second word on.
  else if k == 92 then 0x74696d6572000000 else if k == 93 then 0x300000010
  else if k == 94 then 0x1c61726d2c else if k == 95 then 0x61726d76382d7469
  else if k == 96 then 0x6d65720000000003 else if k == 97 then 0x30000000d4
  else if k == 98 then 0x10000000d else if k == 99 then 0xff0400000001
  else if k == 100 then 0xe0000ff04 else if k == 101 then 0x10000000b
  else if k == 102 then 0xff0400000001 else if k == 103 then 0xa0000ff04
  else if k == 104 then 0x300000000 else 0xe000000002

/-- `template` from the clocks to the console. -/
@[inline] def templateConsole (k : UInt64) : UInt64 :=
  -- The clock that the next two run on.
  if k == 106 then 0x16170622d else if k == 107 then 0x636c6f636b000000
  else if k == 108 then 0x30000000c else if k == 109 then 0x1c66697865
  else if k == 110 then 0x642d636c6f636b00 else if k == 111 then 0x300000004
  else if k == 112 then 0x12000000000 else if k == 113 then 0x300000004
  else if k == 114 then 0x130016e3600 else if k == 115 then 0x300000004
  else if k == 116 then 0xcc00000005 else if k == 117 then 0x200000001
  -- The real-time clock, from the second word on.
  else if k == 118 then 0x7274634039303130 else if k == 119 then 0x3030300000000003
  else if k == 120 then 0x180000001c else if k == 121 then 0x61726d2c706c3033
  else if k == 122 then 0x310061726d2c7072 else if k == 123 then 0x696d6563656c6c00
  else if k == 124 then 0x300000010 else if k == 125 then 0x8400000000
  else if k == 126 then 0x901000000000000 else if k == 127 then 0x100000000003
  else if k == 128 then 0x400000140 else if k == 129 then 0x500000003
  else if k == 130 then 0x900000148 else if k == 131 then 0x6170625f70636c6b
  else if k == 132 then 0x2
  -- The console.
  else if k == 133 then 0x173657269 else if k == 134 then 0x616c403930303030
  else if k == 135 then 0x3030000000000003 else if k == 136 then 0x180000001c
  else if k == 137 then 0x61726d2c706c3031 else if k == 138 then 0x310061726d2c7072
  else if k == 139 then 0x696d6563656c6c00 else if k == 140 then 0x300000010
  else if k == 141 then 0x8400000000 else if k == 142 then 0x900000000000000
  else if k == 143 then 0x100000000003 else if k == 144 then 0xc000000d4 else if k == 145 then 0x0
  else if k == 146 then 0x400000003 else if k == 147 then 0x800000140
  else if k == 148 then 0x500000005 else if k == 149 then 0x300000011
  else if k == 150 then 0x14875617274 else if k == 151 then 0x636c6b006170625f
  else if k == 152 then 0x70636c6b00000000 else 0x200000001

/-- `template` from `reserved-memory` to the last device's own pool. -/
@[inline] def templatePools (k : UInt64) : UInt64 :=
  -- `reserved-memory`, from the second word on.
  if k == 154 then 0x7265736572766564 else if k == 155 then 0x2d6d656d6f727900
  else if k == 156 then 0x300000004 else if k == 157 then 0x2 else if k == 158 then 0x300000004
  else if k == 159 then 0x1000000002 else if k == 160 then 0x300000000
  else if k == 161 then 0xec00000001
  -- The disk's pool, from the second word on.
  else if k == 162 then 0x7265737472696374 else if k == 163 then 0x65642d646d612d70
  else if k == 164 then 0x6f6f6c4034303030 else if k == 165 then 0x3030303000000000
  else if k == 166 then 0x300000014 else if k == 167 then 0x1c72657374
  else if k == 168 then 0x7269637465642d64 else if k == 169 then 0x6d612d706f6f6c00
  else if k == 170 then 0x300000010 else if k == 171 then 0x8400000000
  else if k == 172 then 0x4000000000000000 else if k == 173 then 0x80000000000003
  else if k == 174 then 0x4000000cc else if k == 175 then 0x200000002
  -- The network device's pool.
  else if k == 176 then 0x172657374 else if k == 177 then 0x7269637465642d64
  else if k == 178 then 0x6d612d706f6f6c40 else if k == 179 then 0x3430383030303030
  else if k == 180 then 0x3 else if k == 181 then 0x140000001c
  else if k == 182 then 0x7265737472696374 else if k == 183 then 0x65642d646d612d70
  else if k == 184 then 0x6f6f6c0000000003 else if k == 185 then 0x1000000084
  else if k == 186 then 0x40800000 else if k == 187 then 0x200000 else if k == 188 then 0x300000004
  else if k == 189 then 0xcc00000004 else if k == 190 then 0x200000001
  -- The pool of the console that is typed to at, from the second word on.
  else if k == 191 then 0x7265737472696374 else if k == 192 then 0x65642d646d612d70
  else if k == 193 then 0x6f6f6c4034306130 else if k == 194 then 0x3030303000000000
  else if k == 195 then 0x300000014 else if k == 196 then 0x1c72657374
  else if k == 197 then 0x7269637465642d64 else if k == 198 then 0x6d612d706f6f6c00
  else if k == 199 then 0x300000010 else if k == 200 then 0x8400000000
  else if k == 201 then 0x40a0000000000000 else if k == 202 then 0x20000000000003
  else if k == 203 then 0x4000000cc else if k == 204 then 0x700000002
  -- The pool for random numbers.
  else if k == 205 then 0x172657374 else if k == 206 then 0x7269637465642d64
  else if k == 207 then 0x6d612d706f6f6c40 else if k == 208 then 0x3430633030303030
  else if k == 209 then 0x3 else if k == 210 then 0x140000001c
  else if k == 211 then 0x7265737472696374 else if k == 212 then 0x65642d646d612d70
  else if k == 213 then 0x6f6f6c0000000003 else if k == 214 then 0x1000000084
  else if k == 215 then 0x40c00000 else if k == 216 then 0x200000 else if k == 217 then 0x300000004
  else if k == 218 then 0xcc00000008 else if k == 219 then 0x200000001
  -- The sockets' pool, from the second word on.
  else if k == 220 then 0x7265737472696374 else if k == 221 then 0x65642d646d612d70
  else if k == 222 then 0x6f6f6c4034306530 else if k == 223 then 0x3030303000000000
  else if k == 224 then 0x300000014 else if k == 225 then 0x1c72657374
  else if k == 226 then 0x7269637465642d64 else if k == 227 then 0x6d612d706f6f6c00
  else if k == 228 then 0x300000010 else if k == 229 then 0x8400000000
  else if k == 230 then 0x40e0000000000000 else if k == 231 then 0x20000000000003
  else if k == 232 then 0x4000000cc else if k == 233 then 0x900000002
  -- The window's pool.
  else if k == 234 then 0x172657374 else if k == 235 then 0x7269637465642d64
  else if k == 236 then 0x6d612d706f6f6c40 else if k == 237 then 0x3431303030303030
  else if k == 238 then 0x3 else if k == 239 then 0x140000001c
  else if k == 240 then 0x7265737472696374 else if k == 241 then 0x65642d646d612d70
  else if k == 242 then 0x6f6f6c0000000003 else if k == 243 then 0x1000000084
  else if k == 244 then 0x41000000 else if k == 245 then 0x0 else if k == 246 then 0x300000004
  else if k == 247 then 0xcc00000003 else 0x200000001

/-- `template` from what a guest has with a common pool to the disk. -/
@[inline] def templateCommon (k : UInt64) : UInt64 :=
  -- The RAM for large buffers, from the second word on.
  if k == 249 then 0x6c696e75782c636d else if k == 250 then 0x6100000000000003
  else if k == 251 then 0x100000001c else if k == 252 then 0x7368617265642d64
  else if k == 253 then 0x6d612d706f6f6c00 else if k == 254 then 0x300000000
  else if k == 255 then 0x19800000003 else if k == 256 then 0x1a4 else if k == 257 then 0x300000008
  else if k == 258 then 0x1b800000000 else if k == 259 then 0x200000000000003
  else if k == 260 then 0x8000001c0 else if k == 261 then 0x400000 else if k == 262 then 0x300000010
  else if k == 263 then 0x1cc00000000 else if k == 264 then 0x0 else if k == 265 then 0x2
  else if k == 266 then 0x200000001
  -- `dma-bus`, from the second word on.
  else if k == 267 then 0x646d612d62757300 else if k == 268 then 0x30000000b
  else if k == 269 then 0x1c73696d70 else if k == 270 then 0x6c652d6275730000
  else if k == 271 then 0x300000004 else if k == 272 then 0x2 else if k == 273 then 0x300000004
  else if k == 274 then 0x1000000002 else if k == 275 then 0x300000000
  else if k == 276 then 0xec00000003 else if k == 277 then 0x1800000154
  else if k == 278 then 0x40000000 else if k == 279 then 0x40000000 else if k == 280 then 0x0
  else if k == 281 then 0x300000004 else if k == 282 then 0x16000000000
  else if k == 283 then 0x300000004 else if k == 284 then 0xcc00000006
  else if k == 285 then 0x200000001
  -- The disk, from the second word on.
  else if k == 286 then 0x76697274696f5f6d else if k == 287 then 0x6d696f4061303030
  else if k == 288 then 0x3030300000000003 else if k == 289 then 0xc0000001c
  else if k == 290 then 0x76697274696f2c6d else if k == 291 then 0x6d696f0000000003
  else if k == 292 then 0x1000000084 else if k == 293 then 0xa000000 else if k == 294 then 0x1000
  else if k == 295 then 0x30000000c else if k == 296 then 0xd400000000
  else if k == 297 then 0x100000004 else if k == 298 then 0x300000000
  else if k == 299 then 0xf400000003 else if k == 300 then 0x400000000 else if k == 301 then 0x3
  else if k == 302 then 0x800000184 else if k == 303 then 0x646d612d6d656d00 else 0x200000001

/-- `template` from the screen to the pointer. -/
@[inline] def templateInputs (k : UInt64) : UInt64 :=
  -- The screen, from the second word on.
  if k == 305 then 0x76697274696f5f6d else if k == 306 then 0x6d696f4061303031
  else if k == 307 then 0x3030300000000003 else if k == 308 then 0xc0000001c
  else if k == 309 then 0x76697274696f2c6d else if k == 310 then 0x6d696f0000000003
  else if k == 311 then 0x1000000084 else if k == 312 then 0xa001000 else if k == 313 then 0x1000
  else if k == 314 then 0x30000000c else if k == 315 then 0xd400000000
  else if k == 316 then 0x200000004 else if k == 317 then 0x300000000
  else if k == 318 then 0xf400000003 else if k == 319 then 0x400000104
  else if k == 320 then 0x300000002
  -- The keyboard.
  else if k == 321 then 0x176697274 else if k == 322 then 0x696f5f6d6d696f40
  else if k == 323 then 0x6130303230303000 else if k == 324 then 0x30000000c
  else if k == 325 then 0x1c76697274 else if k == 326 then 0x696f2c6d6d696f00
  else if k == 327 then 0x300000010 else if k == 328 then 0x8400000000
  else if k == 329 then 0xa00200000000000 else if k == 330 then 0x100000000003
  else if k == 331 then 0xc000000d4 else if k == 332 then 0x3 else if k == 333 then 0x400000003
  else if k == 334 then 0xf4 else if k == 335 then 0x300000004 else if k == 336 then 0x10400000003
  else if k == 337 then 0x200000001
  -- The pointer, from the second word on.
  else if k == 338 then 0x76697274696f5f6d else if k == 339 then 0x6d696f4061303033
  else if k == 340 then 0x3030300000000003 else if k == 341 then 0xc0000001c
  else if k == 342 then 0x76697274696f2c6d else if k == 343 then 0x6d696f0000000003
  else if k == 344 then 0x1000000084 else if k == 345 then 0xa003000 else if k == 346 then 0x1000
  else if k == 347 then 0x30000000c else if k == 348 then 0xd400000000
  else if k == 349 then 0x400000004 else if k == 350 then 0x300000000
  else if k == 351 then 0xf400000003 else if k == 352 then 0x400000104 else 0x300000002

/-- `template` from the network device to the last one. -/
@[inline] def templateDevices (k : UInt64) : UInt64 :=
  -- The network device.
  if k == 354 then 0x176697274 else if k == 355 then 0x696f5f6d6d696f40
  else if k == 356 then 0x6130303430303000 else if k == 357 then 0x30000000c
  else if k == 358 then 0x1c76697274 else if k == 359 then 0x696f2c6d6d696f00
  else if k == 360 then 0x300000010 else if k == 361 then 0x8400000000
  else if k == 362 then 0xa00400000000000 else if k == 363 then 0x100000000003
  else if k == 364 then 0xc000000d4 else if k == 365 then 0x5 else if k == 366 then 0x400000003
  else if k == 367 then 0xf4 else if k == 368 then 0x300000004 else if k == 369 then 0x0
  else if k == 370 then 0x300000008 else if k == 371 then 0x184646d612d
  else if k == 372 then 0x6d656d0000000002
  -- The console that is typed to at.
  else if k == 373 then 0x176697274 else if k == 374 then 0x696f5f6d6d696f40
  else if k == 375 then 0x6130303530303000 else if k == 376 then 0x30000000c
  else if k == 377 then 0x1c76697274 else if k == 378 then 0x696f2c6d6d696f00
  else if k == 379 then 0x300000010 else if k == 380 then 0x8400000000
  else if k == 381 then 0xa00500000000000 else if k == 382 then 0x100000000003
  else if k == 383 then 0xc000000d4 else if k == 384 then 0x6 else if k == 385 then 0x400000003
  else if k == 386 then 0xf4 else if k == 387 then 0x300000004 else if k == 388 then 0x0
  else if k == 389 then 0x300000008 else if k == 390 then 0x184646d612d
  else if k == 391 then 0x6d656d0000000002
  -- The source of random numbers.
  else if k == 392 then 0x176697274 else if k == 393 then 0x696f5f6d6d696f40
  else if k == 394 then 0x6130303630303000 else if k == 395 then 0x30000000c
  else if k == 396 then 0x1c76697274 else if k == 397 then 0x696f2c6d6d696f00
  else if k == 398 then 0x300000010 else if k == 399 then 0x8400000000
  else if k == 400 then 0xa00600000000000 else if k == 401 then 0x100000000003
  else if k == 402 then 0xc000000d4 else if k == 403 then 0x7 else if k == 404 then 0x400000003
  else if k == 405 then 0xf4 else if k == 406 then 0x300000004 else if k == 407 then 0x0
  else if k == 408 then 0x300000008 else if k == 409 then 0x184646d612d
  else if k == 410 then 0x6d656d0000000002
  -- The sockets.
  else if k == 411 then 0x176697274 else if k == 412 then 0x696f5f6d6d696f40
  else if k == 413 then 0x6130303730303000 else if k == 414 then 0x30000000c
  else if k == 415 then 0x1c76697274 else if k == 416 then 0x696f2c6d6d696f00
  else if k == 417 then 0x300000010 else if k == 418 then 0x8400000000
  else if k == 419 then 0xa00700000000000 else if k == 420 then 0x100000000003
  else if k == 421 then 0xc000000d4 else if k == 422 then 0x8 else if k == 423 then 0x400000003
  else if k == 424 then 0xf4 else if k == 425 then 0x300000004 else if k == 426 then 0x0
  else if k == 427 then 0x300000008 else if k == 428 then 0x184646d612d else 0x6d656d0000000002

/-- `template` from the end of the nodes on. -/
@[inline] def templateEnd (k : UInt64) : UInt64 :=
  -- The end.
  if k == 430 then 0x200000009
  -- The strings block.
  else if k == 431 then 0x2361646472657373 else if k == 432 then 0x2d63656c6c730000
  else if k == 433 then 0x2373697a652d6365 else if k == 434 then 0x6c6c7300636f6d70
  else if k == 435 then 0x617469626c650000 else if k == 436 then 0x6d6f64656c000000
  else if k == 437 then 0x696e746572727570 else if k == 438 then 0x742d706172656e74
  else if k == 439 then 0x6c696e75 else if k == 440 then 0x782c696e69747264
  else if k == 441 then 0x2d73746172740000 else if k == 442 then 0x6c696e75782c696e
  else if k == 443 then 0x697472642d656e64 else if k == 444 then 0x626f6f74
  else if k == 445 then 0x6172677300000000 else if k == 446 then 0x6465766963655f74
  else if k == 447 then 0x7970650072656700 else if k == 448 then 0x656e61626c652d6d
  else if k == 449 then 0x6574686f64000000 else if k == 450 then 0x6d6574686f640000
  else if k == 451 then 0x23696e7465727275 else if k == 452 then 0x70742d63656c6c73
  else if k == 453 then 0x696e7465 else if k == 454 then 0x72727570742d636f
  else if k == 455 then 0x6e74726f6c6c6572 else if k == 456 then 0x7068616e
  else if k == 457 then 0x646c6500696e7465 else if k == 458 then 0x7272757074730000
  else if k == 459 then 0x616c776179732d6f else if k == 460 then 0x6e00000072616e67
  else if k == 461 then 0x65730000646d612d else if k == 462 then 0x636f686572656e74
  else if k == 463 then 0x6d656d6f else if k == 464 then 0x72792d726567696f
  else if k == 465 then 0x6e0000007374646f else if k == 466 then 0x75742d7061746800
  else if k == 467 then 0x23636c6f636b2d63 else if k == 468 then 0x656c6c7300000000
  else if k == 469 then 0x636c6f636b2d6672 else if k == 470 then 0x657175656e637900
  else if k == 471 then 0x636c6f636b730000 else if k == 472 then 0x636c6f636b2d6e61
  else if k == 473 then 0x6d657300646d612d else if k == 474 then 0x72616e6765730000
  else if k == 475 then 0x23696e746572636f else if k == 476 then 0x6e6e6563742d6365
  else if k == 477 then 0x6c6c7300696e7465 else if k == 478 then 0x72636f6e6e656374
  else if k == 479 then 0x73000000696e7465 else if k == 480 then 0x72636f6e6e656374
  else if k == 481 then 0x2d6e616d65730000 else if k == 482 then 0x7265757361626c65
  else if k == 483 then 0x6c696e75 else if k == 484 then 0x782c636d612d6465
  else if k == 485 then 0x6661756c74000000 else if k == 486 then 0x73697a6500000000
  else if k == 487 then 0x616c69676e6d656e else if k == 488 then 0x74000000616c6c6f
  else if k == 489 then 0x632d72616e676573 else 0x0

/-- Words `2 * k` and `2 * k + 1` of the template, the first in the high half,
with 0 for what differs between guests.  The compiler makes tables of it. -/
@[inline] def template (k : UInt64) : UInt64 :=
  if k < 72 then templateStart k else if k < 106 then templateRest k
  else if k < 154 then templateConsole k else if k < 249 then templatePools k
  else if k < 305 then templateCommon k else if k < 354 then templateInputs k
  else if k < 430 then templateDevices k else templateEnd k

/-- Word `k` of the template, filled in for a guest.  `size` is the tree's length
in words, and `i` the processor whose node the word is in. -/
@[inline] def fill (k size i text ram start stop window common : UInt64) : UInt64 :=
  if k == 1 then 4 * size
  -- Where the nodes begin: after the header, the reservation if there is one, and four zeros.
  else if k == 2 then if common == 0 then 56 else 72
  -- Where the names of properties begin: they are the last 119 words.
  else if k == 3 then 4 * (size - 119)
  else if k == 9 then 4 * (size - if common == 0 then 133 else 137)
  -- The size of the common pool, whose high half is 0.
  else if k == 13 then common % 0x100000000
  else if k == 54 then start >>> 32
  else if k == 55 then start % 0x100000000
  else if k == 59 then stop >>> 32
  else if k == 60 then stop % 0x100000000
  else if k == 62 then text + 1
  else if k == 88 then ram >>> 32
  else if k == 89 then ram % 0x100000000
  -- The digit in the processor's name, and its number.
  else if k == 104 then (48 + i) <<< 24
  else if k == 119 then i
  -- The size of the window's pool, whose high half is 0.
  else if k == 491 then window % 0x100000000
  -- The RAM beyond the common pool.
  else if k == 528 then (0x40000000 + common) % 0x100000000
  else if k == 529 then (ram - common) >>> 32
  else if k == 530 then (ram - common) % 0x100000000
  -- What the devices reach on their bus.
  else if k == 561 then common % 0x100000000
  -- Whether a device names its own pool or that bus.
  else if k == 601 then if common == 0 then 260 else 372
  else if k == 602 then if common == 0 then 2 else 6
  else if k == 738 then if common == 0 then 260 else 372
  else if k == 739 then if common == 0 then 4 else 6
  else if k == 776 then if common == 0 then 260 else 372
  else if k == 777 then if common == 0 then 7 else 6
  else if k == 814 then if common == 0 then 260 else 372
  else if k == 815 then if common == 0 then 8 else 6
  else if k == 852 then if common == 0 then 260 else 372
  else if k == 853 then if common == 0 then 9 else 6
  else if k % 2 == 0 then template (k / 2) >>> 32
  else template (k / 2) % 0x100000000

/-- Leaves out what is from word `start` of the template on, `words` of them, if the guest
does not `have` them. -/
@[inline] def skip (has start words k : UInt64) : UInt64 :=
  if has == 0 && start ≤ k then k + words else k

/-- The word of the template that is at `k` in the tree of a guest with one processor and a
command line of one word, if `k` is beyond the processor and counts the reservation and what
`chosen` says of the console. -/
@[inline] def spot (has window common k : UInt64) : UInt64 :=
  let k := skip (console has) 266 41 k
  -- The node around the pools, the pools, and the RAM for large buffers.
  let k := skip (pools has window) 307 16 k
  let k := skip (own (disk has) common) 323 29 k
  let k := skip (own (network has) common) 352 29 k
  let k := skip (own (terminal has) common) 381 29 k
  let k := skip (own (entropy has) common) 410 29 k
  let k := skip (own (socket has) common) 439 29 k
  let k := skip window 468 29 k
  let k := skip common 497 35 k
  let k := skip (pools has window) 532 1 k
  -- The devices' way to a common pool, and the devices.
  let k := skip common 533 38 k
  let k := skip (disk has) 571 33 k
  let k := skip (both (disk has) common) 603 5 k
  let k := skip window 609 33 k
  let k := skip (hears has) 642 66 k
  let k := skip (network has) 708 33 k
  let k := skip (both (network has) common) 740 5 k
  let k := skip (terminal has) 746 33 k
  let k := skip (both (terminal has) common) 778 5 k
  let k := skip (entropy has) 784 33 k
  let k := skip (both (entropy has) common) 816 5 k
  let k := skip (socket has) 822 33 k
  skip (both (socket has) common) 854 5 k

/-- Word `n` of the tree, if `n` counts the reservation of a common pool also where there is
none. -/
@[inline] def counted (n processors text ram start stop has window common : UInt64) : UInt64 :=
  let texts := text / 4 + 1
  if n - 64 < texts then 0x100000000 + (n - 64)
  else
    -- Where the word would be if the command line had one, and the guest a console.
    let j := skip (console has) 65 7 (if n < 64 then n else n - texts + 1)
    let i := (j - 102) / 24
    let k :=
      if i < processors then 102 + (j - 102) % 24
      else if j < 102 then j
      else spot has window common (j - 24 * (processors - 1))
    fill k (351 + texts + 24 * processors + someWords has window common) i text ram start stop
      window common

/-- Word `n` of the tree.  From `2 ^ 32` the answer means a word of the command
line and the zeros after it, counted from there. -/
@[export odo_core_device_tree_word]
def word (n processors text ram start stop has window common : UInt64) : UInt64 :=
  counted (skip common 10 4 n) processors text ram start stop has window common

end Odo.Core.DeviceTree
