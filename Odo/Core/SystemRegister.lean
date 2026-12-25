-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Trapped system registers: the core

The code that runs.  `classify` says how a trapped access is answered, and `view`
what the guest reads of an identification register.
`Odo.Refinement.SystemRegister` proves that both are the specification's.
-/

namespace Odo.Core.SystemRegister

/-- What answers an access: bits 10:8 of `classify`'s answer.  `rest` is `CRn`,
`op1`, `op2` and `op0`, lowest first. -/
@[inline] def kind (rest crm read : UInt64) : UInt64 :=
  let key := rest * 0x400 + crm * 2
  if rest / 0x400 == 3 && rest % 0x80 == 0 && 1 ≤ crm && crm < 8 then
    if read == 1 then 2 else 0
  else if key == 0x32f800 then if read == 1 then 4 else 0
  else if key == 0x30f804 then 5
  else if key == 0x32f804 then 6
  else if key == 0x34f804 then 7
  else if rest / 0x200 == 5 && rest % 0x80 == 0 then 1
  else if key == 0x320400 || key == 0x200004 || key == 0x240004 || key == 0x240000 ||
      key == 0x240006 || key == 0x24000c || key == 0x280406 || key == 0x280408 ||
      key == 0x2c1c10 || key == 0x2c1c12 || key == 0x20c008 || key == 0x20c00a then 1
  else if key == 0x200400 || key == 0x280402 || key == 0x2c1c1c || key == 0x20c002 then
    if read == 1 then 1 else 0
  else if key == 0x141c0c || key == 0x141c14 || key == 0x141c1c || key == 0x280400 then
    if read == 1 then 0 else 1
  else 0

/-- How an access is answered, from its syndrome:

| Bits | Content |
|---|---|
| 4:0 | the general-purpose register; 31 is the zero register |
| 5 | set if the guest reads the system register |
| 10:8 | 0 undefined; 1 reads zero,
  ignores writes; 2 identification register; 4 to 7 the physical timer's count, remaining time,
    control and compare value |
| 22:16 | `CRm` and `op2`, which name an identification register to `view` |
-/
@[export odo_core_sysreg_classify]
def classify (esr : UInt64) : UInt64 :=
  let crm := esr / 2 % 16
  let rest := esr / 0x400 % 0x1000
  let read := esr % 2
  esr / 0x20 % 0x20 + read * 0x20 + kind rest crm read * 0x100 +
    rest / 0x80 % 8 * 0x10000 + crm * 0x80000

/-- What a guest reads of the identification register `register`, bits 22:16 of
`classify`'s answer, where the hardware holds `hardware`. -/
@[export odo_core_sysreg_view]
def view (register hardware : UInt64) : UInt64 :=
  if register == 0x20 then hardware &&& 0xff0f000000ff0000 ||| 0x11
  else if register == 0x21 then hardware &&& 0xf0
  else if register == 0x28 then 0x101006
  else if register == 0x30 then hardware &&& 0x0000f000f0fffff0
  else if register == 0x31 then hardware &&& 0xf0000f
  else if register == 0x38 then hardware &&& 0xffff0fff
  else if register == 0x39 then hardware &&& 0xf0f00f
  else if register == 0x3a then hardware &&& 0xf00ff
  else 0

end Odo.Core.SystemRegister
