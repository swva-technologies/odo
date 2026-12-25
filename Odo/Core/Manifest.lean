-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The manifest: the validator that runs

Each function checks one row and is linked into `rust/odo-core-manifest`, which
reads the rows and runs the loops of `Odo.Refinement.Manifest.validate`.
`Odo.Spec.Manifest` says what a manifest is and why one is refused.

An answer below 2^63 is what the row leaves to the next one: the lowest number
that row may use, or the budgets given out so far, 16 bits for each core.  Any other is a refusal, 2^63
and the refusal's code.
-/

namespace Odo.Core.Manifest

/-- A refusal, by its code. -/
@[inline] def refuse (code : UInt64) : UInt64 := 0x8000000000000000 + code

/-- `rest`, if the condition holds. -/
@[inline] def need (c : Bool) (code rest : UInt64) : UInt64 := if c then rest else refuse code

/-- The words of a row of each table. -/
@[inline] def width (table : UInt64) : UInt64 :=
  if table == 0 then 2 else if table == 1 then 5 else if table == 2 then 6
  else if table == 3 then 3 else if table == 4 then 5 else if table == 5 then 5 else 3

/-- The most rows of each table. -/
@[inline] def limit (table : UInt64) : UInt64 :=
  if table == 0 then 32 else if table == 1 then 64 else if table == 2 then 64
  else if table == 3 then 32 else if table == 4 then 128 else 256

/-- The word the first table starts at. -/
@[export odo_core_manifest_begin] def begin (magic length : UInt64) : UInt64 :=
  need (magic == 0x3154464e4d4f444f && decide (10 ≤ length)) 1 10

/-- The word after table `table`, which has `count` rows and starts at word
`start` of `length`.  The last table must end the manifest. -/
@[export odo_core_manifest_table] def table (table start count length : UInt64) : UInt64 :=
  need (decide (table < 9) && decide (count ≤ limit table) && decide (length < 0x100000000) &&
      decide (start ≤ length) && decide (width table * count ≤ length - start) &&
      (table != 8 || width table * count == length - start)) 1
    (start + width table * count)

/-- Whether information may flow from one label to another. -/
@[inline] def flowsTo (a b : UInt64) : Bool := a &&& b == a

/-- One domain. -/
@[export odo_core_manifest_domain] def domain (domains label reach : UInt64) : UInt64 :=
  need (decide (label < 4)) 2 <| need (reach >>> domains == 0) 6 0

/-- One domain against another. -/
@[export odo_core_manifest_flow] def flow (label reach other otherLabel : UInt64) : UInt64 :=
  let declared := (reach >>> other) &&& 1 == 1
  let permitted := flowsTo label otherLabel
  need (!declared || permitted) 3 <| need (!permitted || declared) 4 0

/-- One image. -/
@[export odo_core_manifest_image] def image (lowest item : UInt64) : UInt64 :=
  need (decide (item < 256) && decide (lowest ≤ item)) 5 (item + 1)

/-- What something is given to run with. -/
@[inline] def run (used core priority budget period : UInt64) : UInt64 :=
  let share := (budget * 1000 + period - 1) / period
  let shift := core * 16
  let before := (used >>> shift) &&& 0xffff
  need (decide (core < 4) && decide (priority < 256)) 11 <|
  need (decide (0 < budget) && decide (budget ≤ period) &&
    decide (period ≤ 0x40000000000000)) 12 <|
  need (decide (before ≤ 1000) && decide (share ≤ 1000 - before)) 13 (used + share <<< shift)

/-- One program. -/
@[export odo_core_manifest_program] def program
    (used domains images domain image core priority budget period : UInt64) : UInt64 :=
  need (decide (domain < domains)) 6 <| need (decide (image < images)) 7 <|
  run used core priority budget period

/-- One machine. -/
@[export odo_core_manifest_machine] def machine
    (lowest programs images monitor image flags : UInt64) : UInt64 :=
  need (decide (monitor < programs)) 8 <| need (decide (lowest ≤ monitor)) 14 <|
  need (decide (image < images)) 7 <| need (decide (flags < 4)) 15 (monitor + 1)

/-- One virtual CPU. -/
@[export odo_core_manifest_vcpu] def vcpu
    (used machines machine core priority budget period : UInt64) : UInt64 :=
  need (decide (machine < machines)) 9 <| run used core priority budget period

/-- An owner, then the rest of its row. -/
@[inline] def owned (programs machines guest owner rest : UInt64) : UInt64 :=
  need (decide (guest < 2)) 15 <| need (guest != 0 || decide (owner < programs)) 8 <|
  need (guest != 1 || decide (owner < machines)) 9 rest

/-- One region. -/
@[export odo_core_manifest_region] def region
    (lowest programs machines base length use guest owner : UInt64) : UInt64 :=
  need (decide (use < 4)) 15 <| owned programs machines guest owner <|
  need (base &&& 0xfff == 0 && length &&& 0xfff == 0 && decide (0 < length) &&
    decide (length ≤ 0x10000000000) && decide (base ≤ 0x10000000000 - length)) 16 <|
  need (decide (lowest ≤ base)) 17 <| need (use != 3 || guest == 0) 18 (base + length)

/-- One share, of a region with this use and owner.  `flags` are the machine's
that owns the region, if one does. -/
@[export odo_core_manifest_share] def share
    (lowest programs regions region program write use guest flags ownerLabel label : UInt64) :
    UInt64 :=
  let key := region * 256 + program
  need (decide (program < programs)) 8 <| need (decide (write < 2)) 15 <|
  need (decide (region < regions)) 10 <| need (decide (lowest ≤ key)) 19 <|
  need (use == 1 || (use == 0 && guest == 1 && flags &&& 2 == 2)) 20 <|
  need (flowsTo ownerLabel label && (write != 1 || flowsTo label ownerLabel)) 21 (key + 1)

/-- One interrupt. -/
@[export odo_core_manifest_interrupt] def interrupt
    (lowest programs machines number guest owner : UInt64) : UInt64 :=
  need (decide (32 ≤ number) && decide (number < 512)) 22 <|
  need (decide (lowest ≤ number)) 23 <| owned programs machines guest owner (number + 1)

/-- One channel, between programs with these labels. -/
@[export odo_core_manifest_channel] def channel
    (lowest programs source target signal sourceLabel targetLabel : UInt64) : UInt64 :=
  let key := (source * 256 + target) * 2 + signal
  need (decide (source < programs) && decide (target < programs)) 8 <|
  need (decide (signal < 2)) 15 <| need (source != target) 24 <|
  need (decide (lowest ≤ key)) 19 <|
  need (if signal == 1 then flowsTo sourceLabel targetLabel else sourceLabel == targetLabel) 25
    (key + 1)

end Odo.Core.Manifest
