-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.System.Authority.Spec
import Odo.System.Authority.Theorems
import Odo.System.Delivery.Spec
import Odo.System.Delivery.Theorems
import Odo.System.Grant.Spec
import Odo.System.Grant.Theorems
import Odo.System.Manifest.Spec
import Odo.System.Manifest.Theorems

/-!
# Odo on seLe4n

Root of the `OdoSystem` library: Odo composed with the seLe4n kernel model.
This is the only part of Odo that imports seLe4n.  Its units:

* `Authority`: the kernel objects that one VM's monitor holds.
* `Delivery`: how the kernel delivers Odo's messages.
* `Grant`: granted blocks are untypeds that share no byte.
* `Manifest`: the manifest's limits are the kernel's.
-/
