-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# One terminal for many machines: specification

A person at one terminal reads what several machines write, and types to one of them at a time.
Odo is stream 0, and the machines are the streams from 1 to 9.

**A machine's text is hostile.**  A terminal takes orders in the text that it shows: to move, to
erase, to answer as if the person had typed.  So a machine's text reaches it only as printable
ASCII.  Whole escape sequences are left out, with every other control character, a tab is a space, and any character
beyond ASCII is a question mark (`clean`).

**Every row says whose it is.**  It begins with the stream's digit, and no row is longer than a
terminal's, so a machine cannot write what looks like the beginning of another's row, or of Odo's.
A row that is broken because it is long goes on in a row whose mark says so.

**Who is chosen.**  While Odo hears, a digit chooses a machine, and every machine's whole rows are
shown.  The chosen machine hears what is typed, and its text is shown at once, a prompt too.
The others' rows are not shown then, so that none can drown it.  Control and `]` bring the
person back to Odo from any machine, and no machine hears that.
-/

namespace Odo.Spec.Multiplexer

/-! ## What is shown of a text -/

/-- Where in an escape sequence a stream is. -/
inductive Escape where
  /-- In none. -/
  | plain
  /-- After its first character. -/
  | begun
  /-- Among the numbers of an order, which one letter ends. -/
  | order
  /-- In a text for the terminal, such as a title, which has an end of its own. -/
  | text
  deriving DecidableEq, Repr

/-- What is shown of one byte. -/
inductive Shown where
  /-- Nothing. -/
  | nothing
  /-- A character. -/
  | character (c : UInt8)
  /-- The end of the row. -/
  | ending
  deriving DecidableEq, Repr

/-- What is shown of a stream's next byte. -/
def clean (e : Escape) (b : UInt8) : Escape × Shown :=
  -- The end of a row ends everything, so nobody's text is lost for longer.
  if b = 10 then (.plain, .ending)
  else if b = 27 then (.begun, .nothing)
  else match e with
    | .plain =>
      if 32 ≤ b ∧ b ≤ 126 then (.plain, .character b)
      else if b = 9 then (.plain, .character 32)
      -- The first byte of a character beyond ASCII.  Those that follow are below.
      else if 192 ≤ b then (.plain, .character 63)
      else (.plain, .nothing)
    | .begun =>
      if b = 91 then (.order, .nothing)
      else if b = 93 ∨ b = 80 ∨ b = 88 ∨ b = 94 ∨ b = 95 then (.text, .nothing)
      else if 32 ≤ b ∧ b ≤ 47 then (.begun, .nothing)
      else (.plain, .nothing)
    | .order => if 32 ≤ b ∧ b ≤ 63 then (.order, .nothing) else (.plain, .nothing)
    | .text => if b = 7 then (.plain, .nothing) else (.text, .nothing)

/-! ## The terminal -/

/-- The most characters of a stream in one row.  With its mark, a row fits in 80 columns. -/
def width : Nat := 76

/-- The most streams, with Odo's. -/
def streams : Nat := 10

/-- A row that a stream has begun. -/
structure Row where
  /-- What it says so far. -/
  text : List UInt8 := []
  /-- It goes on from a row that was full. -/
  goesOn : Bool := false
  deriving DecidableEq, Repr

/-- The terminal, and what is kept for each stream. -/
structure Screen where
  /-- The stream that hears: a machine, or 0 for Odo. -/
  focus : Nat
  /-- Where each stream is in an escape sequence. -/
  escapes : Nat → Escape
  /-- Each stream's last row, which did not end. -/
  rows : Nat → Row

/-- At the start Odo hears, and nobody said anything. -/
def Screen.new : Screen := ⟨0, fun _ => .plain, fun _ => {}⟩

/-- A value for one stream. -/
def change {α : Type} (f : Nat → α) (stream : Nat) (value : α) : Nat → α :=
  fun s => if s = stream then value else f s

/-- What a row begins with: whose it is. -/
def mark (stream : Nat) (goesOn : Bool) : List UInt8 :=
  [.ofNat (48 + stream), if goesOn then 43 else 124, 32]

/-- The end of a row, as a terminal has it. -/
def ending : List UInt8 := [13, 10]

/-- What the terminal shows of a row that a stream has begun: nothing if it is empty. -/
def begun (stream : Nat) (row : Row) : List UInt8 :=
  if row.text = [] then [] else mark stream row.goesOn ++ row.text

/-- The row at the bottom that did not end: the chosen machine's. -/
def Screen.last (s : Screen) : List UInt8 := if s.focus = 0 then [] else begun s.focus (s.rows s.focus)

/-- Ends the row at the bottom, if there is one. -/
def Screen.close (s : Screen) : List UInt8 := if s.last = [] then [] else ending

/-- Where a stream's rows go. -/
inductive Place where
  /-- They are shown when they are whole. -/
  | whole
  /-- They are shown at the bottom as they are written. -/
  | bottom
  /-- They are shown when they are whole, above the one at the bottom. -/
  | above
  /-- They are not shown. -/
  | nowhere
  deriving DecidableEq, Repr

/-- Where a stream's rows go while this one is chosen. -/
def place (focus stream : Nat) : Place :=
  if focus = 0 then .whole
  else if stream = focus then .bottom
  else if stream = 0 then .above
  else .nowhere

/-- A stream's row ends, and it begins another.  What the terminal is sent for that. -/
def Screen.finish (s : Screen) (stream : Nat) (full : Bool) : Screen × List UInt8 :=
  let row := s.rows stream
  let whole := mark stream row.goesOn ++ row.text ++ ending
  ({ s with rows := change s.rows stream ⟨[], full⟩ },
    match place s.focus stream with
    | .whole => whole
    -- It is there already, but for its mark if it is empty.
    | .bottom => if row.text = [] then whole else ending
    -- What the chosen machine began is shown again below it.
    | .above => s.close ++ whole ++ s.last
    | .nowhere => [])

/-- A stream's row has one more character. -/
def Screen.add (s : Screen) (stream : Nat) (c : UInt8) : Screen × List UInt8 :=
  let row := s.rows stream
  ({ s with rows := change s.rows stream { row with text := row.text ++ [c] } },
    match place s.focus stream with
    | .bottom => if row.text = [] then mark stream row.goesOn ++ [c] else [c]
    | _ => [])

/-- A stream writes a byte.  What the terminal is sent for that. -/
def Screen.write (s : Screen) (stream : Nat) (b : UInt8) : Screen × List UInt8 :=
  let (e, shown) := clean (s.escapes stream) b
  let s := { s with escapes := change s.escapes stream e }
  match shown with
  | .nothing => (s, [])
  | .ending => s.finish stream false
  | .character c =>
    if (s.rows stream).text.length < width then s.add stream c
    else
      let (s, before) := s.finish stream true
      let (s, after) := s.add stream c
      (s, before ++ after)

/-! ## The keyboard -/

/-- Control and `]`, which bring the person back to Odo. -/
def back : UInt8 := 29

/-- Who hears after a byte is typed, and who hears that byte. -/
def hear (focus machines : Nat) (b : UInt8) : Nat × Option Nat :=
  if focus = 0 then
    if 49 ≤ b.toNat ∧ b.toNat < 49 + machines ∧ b ≤ 57 then (b.toNat - 48, none) else (0, none)
  else if b = back then (0, none)
  else (focus, some focus)

/-- Another stream is chosen.  What it began is shown. -/
def Screen.turnTo (s : Screen) (stream : Nat) : Screen × List UInt8 :=
  if stream = s.focus then (s, [])
  else
    let after := { s with focus := stream }
    (after, s.close ++ after.last)

/-- Somebody types a byte, with this many machines.  Who hears it, and what the terminal is sent. -/
def Screen.type (s : Screen) (machines : Nat) (b : UInt8) : Screen × Option Nat × List UInt8 :=
  let (focus, to) := hear s.focus machines b
  let (s, sent) := s.turnTo focus
  (s, to, sent)

end Odo.Spec.Multiplexer
