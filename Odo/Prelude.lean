-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Odo/blob/main/LICENSE
-/

/-!
# Typed identifiers and errors

Mirrored by the `odo-types` crate, field for field.  Identifiers are wrapper
structures, never `Nat` aliases.
-/

namespace Odo

/-- The upper bound of a 64-bit address: values are `< wordLimit`. -/
def wordLimit : Nat := 2 ^ 64

/-- The stage-2 translation granule Odo maps guest memory with
(`odo_types::PAGE_SIZE`). -/
def pageSize : Nat := 4096

/-- One guest virtual machine (`odo_types::VmId`). -/
structure VmId where
  /-- The raw index. -/
  val : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- One virtual CPU within a guest (`odo_types::VcpuId`). -/
structure VcpuId where
  /-- The raw index. -/
  val : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Why an Odo operation was refused (`odo_types::OdoError`). -/
inductive OdoError where
  /-- An address or length is not aligned to the required granule. -/
  | misaligned
  /-- A region is empty or its end overflows the address space. -/
  | invalidRange
  /-- A region overlaps one already present. -/
  | overlap
  /-- A fixed-capacity table is full. -/
  | capacityExhausted
  /-- No entry matches the request. -/
  | notFound
  deriving DecidableEq, Repr, Inhabited

/-- The stable wire discriminant, equal to `OdoError::code` in Rust. -/
def OdoError.code : OdoError → UInt8
  | .misaligned => 1
  | .invalidRange => 2
  | .overlap => 3
  | .capacityExhausted => 4
  | .notFound => 5

/-- The fixture spelling of each error (`tests/fixtures/*.txt`). -/
def OdoError.fixtureName : OdoError → String
  | .misaligned => "misaligned"
  | .invalidRange => "invalid_range"
  | .overlap => "overlap"
  | .capacityExhausted => "capacity_exhausted"
  | .notFound => "not_found"

/-- Distinct errors have distinct wire codes. -/
theorem OdoError.code_injective {a b : OdoError} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [OdoError.code] at h)

end Odo
