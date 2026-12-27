-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The windows on the screen: the core

The code that runs.  The windows are the caller's, in order, the one in front first.
The core looks at one at a time, for one line of the screen at a time, and says who
draws from a pixel on and up to where.

A place is one word: the column of the picture's first pixel in bits 0 to 15, its line
in 16 to 31, its width in 32 to 47 and its height in 48 to 63.

An answer about a pixel is one word too.  Bits 0 to 15 are a column: whatever the rest
says holds from the pixel up to it, and not at it.  Bits 16 to 19 say who draws: 0 none
of the windows so far, 1 the frame of the one just looked at, 2 its picture and 3 the
bar.  For a picture, bits 32 to 47 are the column in the picture and 48 to 63 the line.
-/

namespace Odo.Core.Windows

/-- The smaller word. -/
@[inline] def least (a b : UInt64) : UInt64 := if a < b then a else b

/-- The larger word. -/
@[inline] def most (a b : UInt64) : UInt64 := if a < b then b else a

/-- 1 if a screen may have this size, 0 if not. -/
@[export odo_core_windows_screen] def screen (width height : UInt64) : UInt64 :=
  if 320 ≤ width && width ≤ 4096 && 200 ≤ height && height ≤ 4096 then 1 else 0

/-- Where a picture of `width` by `height`, wanted at `x` and `y`, is put on a screen of
this size. -/
@[export odo_core_windows_place]
def place (screenWidth screenHeight x y width height : UInt64) : UInt64 :=
  let w := most 1 (least width (screenWidth - 8))
  let h := most 1 (least height (screenHeight - 48))
  let left := most 4 (least x (screenWidth - 4 - w))
  let top := most 44 (least y (screenHeight - 4 - h))
  left + top * 0x10000 + w * 0x100000000 + h * 0x1000000000000

/-- Starts on a pixel of line `y`, before any window is looked at. -/
@[export odo_core_windows_start] def start (screenWidth y : UInt64) : UInt64 :=
  if y < 24 then 0x30000 + screenWidth else screenWidth

/-- Looks at the next window for the pixel in column `x` of line `y`.  `limit` is the
column that the windows before it left. -/
@[export odo_core_windows_look] def look (x y limit place : UInt64) : UInt64 :=
  let left := place &&& 0xffff
  let top := (place >>> 16) &&& 0xffff
  let right := left + ((place >>> 32) &&& 0xffff)
  let bottom := top + (place >>> 48)
  if y + 20 < top || bottom + 4 ≤ y || right + 4 ≤ x then limit
  else if x + 4 < left then least limit (left - 4)
  else if y < top || bottom ≤ y || right ≤ x then 0x10000 + least limit (right + 4)
  else if x < left then 0x10000 + least limit left
  else 0x20000 + least limit right + (x - left) * 0x100000000 + (y - top) * 0x1000000000000

end Odo.Core.Windows
