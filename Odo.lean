-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Odo/blob/main/LICENSE
-/

import Odo.Prelude
import Odo.Spec.GuestMem
import Odo.Extracted.GuestMem
import Odo.Refinement.GuestMem

/-!
# Odo

Root of the kernel-independent `Odo` library.  The tree is split by role:

* `Odo.Prelude` — typed identifiers and the error type, mirrored by the
  `odo-types` crate.
* `Odo.Spec` — what each VMM component must do, stated abstractly.
* `Odo.Extracted` — an executable model of each proved Rust core
  (`rust/odo-core-*`), written to follow the Rust control flow line for line
  and executed against the same conformance fixtures as the Rust code.
* `Odo.Refinement` — proofs that each extracted model refines its spec.
* `Odo.System` (library `OdoSystem`) — Odo composed with seLe4n.
-/
