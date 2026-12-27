-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioInput.Spec

/-!
# Who hears the keyboard: specification

One keyboard and one pointer are for every machine that has a window, and one listener hears
them at a time: the machine in focus, or Odo itself while the user chooses a window.

**A listener believes what it was told.**  It takes a key to be held from when it hears that
the key went down until it hears that it went up.  So a listener that loses the focus is told
that every key went up that it believes held, and one that gains it is told of none.  A key
that is held meanwhile is heard by the new listener only when it goes down again.

**The chord.**  Control, Alt and Escape, with Escape last, bring the focus back to Odo from
any machine.  The machine hears Control and Alt go down, as it must, because no more is known
then.  It does not hear Escape, and hears the other two go up.

**A lost event.**  A machine that does not take its events in time loses some, because the
program that has the keyboard cannot wait for it (`docs/planning/ODO_DESKTOP_PLAN.md` §2).
`settle` says what to tell it then: whatever makes it believe what holds now.
-/

namespace Odo.Spec.Focus

open Odo.Spec.VirtioInput (Event isKey isButton)

/-- Every key's and button's code is below this. -/
def codes : Nat := 320

/-- The keys and buttons that are held, by their codes. -/
abbrev Held : Type := Nat → Bool

/-- No key is held. -/
def nothing : Held := fun _ => false

/-- The keys that are held after one goes down or up. -/
def Held.with (h : Held) (code : Nat) (down : Bool) : Held :=
  fun c => if c = code then down else h c

/-- Whether a key or a button has this code. -/
def exists? (code : Nat) : Bool := isKey code || isButton code

/-- Who hears: a machine, or Odo itself if there is none. -/
abbrev Listener : Type := Option Nat

/-- The last key of the chord: Escape. -/
def chordKey : Nat := 1

/-- The other keys of the chord are held: a Control and an Alt, on either side. -/
def Held.chord (h : Held) : Bool := (h 29 || h 97) && (h 56 || h 100)

/-- What a listener believes after it is told something. -/
def Held.hear (h : Held) : Event → Held
  | .key code down => h.with code down
  | _ => h

/-- What to tell a listener that believes `before`, to have it believe `now`.  There is nothing to
say if it does already. -/
def settle (before now : Held) : List Event :=
  match (List.range codes).filter fun c => before c != now c with
  | [] => []
  | changed => changed.map (fun c => .key c (now c)) ++ [.report]

/-- The keyboard, the pointer and who hears them. -/
structure Seat where
  /-- Who hears them. -/
  focus : Listener
  /-- The keys and buttons that are held. -/
  down : Held
  /-- Those that the listener was told of. -/
  told : Held

/-- What a listener is told. -/
structure Said where
  /-- Who is told. -/
  to : Listener
  /-- What. -/
  event : Event
  deriving DecidableEq, Repr

/-- A seat at the start: Odo hears, and no key is held. -/
def Seat.new : Seat := ⟨none, nothing, nothing⟩

/-- Gives the focus to a listener.  The one that loses it is told that its keys went up. -/
def Seat.turnTo (s : Seat) (listener : Listener) : Seat × List Said :=
  if listener = s.focus then (s, [])
  else ({ s with focus := listener, told := nothing }, (settle s.told nothing).map (⟨s.focus, ·⟩))

/-- Takes an event from the keyboard or the pointer. -/
def Seat.take (s : Seat) : Event → Seat × List Said
  | .key code true =>
    if !exists? code || s.down code then (s, [])
    else
      let s := { s with down := s.down.with code true }
      if code = chordKey && s.down.chord then s.turnTo none
      else ({ s with told := s.told.with code true }, [⟨s.focus, .key code true⟩])
  | .key code false =>
    let up := { s with down := s.down.with code false }
    if s.told code then ({ up with told := s.told.with code false }, [⟨s.focus, .key code false⟩])
    else (up, [])
  | e => (s, [⟨s.focus, e⟩])

end Odo.Spec.Focus
