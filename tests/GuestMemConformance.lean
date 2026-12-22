-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Odo/blob/main/LICENSE
-/

import Odo

/-!
# Guest memory map conformance

Executes the extracted model (`Odo.Extracted.GuestMem`) against
`tests/fixtures/guestmem_conformance.txt`, the fixture the Rust crate's
`tests/conformance.rs` also runs.  Exits non-zero on the first mismatch, on a
malformed line, or on a fixture with no vectors.
-/

open Odo Odo.Spec.GuestMem Odo.Extracted.GuestMem

/-- Parses a `0x`-prefixed 64-bit hexadecimal literal; a wider one is
malformed, never truncated. -/
def parseHex (s : String) : Option UInt64 := do
  let digits ← s.dropPrefix? "0x"
  let digits := digits.toString
  if digits.isEmpty then none
  let value ← digits.foldl (init := some 0) fun acc c => do
    let n ← acc
    let d ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else none
    pure (n * 16 + d)
  if h : value < UInt64.size then some (UInt64.ofNatLT value h) else none

/-- The model's answer to an `insert` line, in fixture spelling. -/
def runInsert (m : Map) (base : Ipa) (size : UInt64) : String × Map :=
  match Region.mk? base size >>= insert m with
  | .ok (i, m') => (s!"ok {i}", m')
  | .error e => (e.fixtureName, m)

/-- Runs every vector; answers the number checked or the first failure. -/
def runFixture (lines : List String) : Except String Nat := do
  let mut map : Option Map := none
  let mut checked := 0
  for (line, n) in lines.zip (List.range' 1 lines.length) do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " " |>.filter (· ≠ "") with
    | ["capacity", c] =>
      let some cap := c.toNat? | throw s!"line {n}: bad capacity"
      map := some (Map.empty cap)
    | "insert" :: b :: l :: expect =>
      let some m := map | throw s!"line {n}: no capacity line"
      let (some base, some size) := (parseHex b, parseHex l) | throw s!"line {n}: bad hex"
      let (got, m') := runInsert m ⟨base⟩ size
      if got ≠ " ".intercalate expect then
        throw s!"line {n}: expected `{" ".intercalate expect}`, model answered `{got}`"
      map := some m'
      checked := checked + 1
    | ["lookup", a, expect] =>
      let some m := map | throw s!"line {n}: no capacity line"
      let some addr := parseHex a | throw s!"line {n}: bad hex"
      let got := (lookup m ⟨addr⟩).map toString |>.getD "none"
      if got ≠ expect then throw s!"line {n}: expected `{expect}`, model answered `{got}`"
      checked := checked + 1
    | _ => throw s!"line {n}: unrecognised `{line}`"
  if checked = 0 then throw "fixture held no vectors"
  return checked

/-- Entry point: `guestmem_conformance [fixture-path]`. -/
def main (args : List String) : IO UInt32 := do
  let path := args.headD "tests/fixtures/guestmem_conformance.txt"
  let text ← IO.FS.readFile path
  match runFixture (text.splitOn "\n") with
  | .ok n => IO.println s!"guestmem conformance: {n} vectors agree"; return 0
  | .error msg => IO.eprintln s!"guestmem conformance FAILED: {msg}"; return 1
