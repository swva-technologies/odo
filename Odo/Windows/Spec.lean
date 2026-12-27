-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The windows on the screen: specification

Several virtual machines show a picture each on one screen.  The program that draws
it keeps the windows in order, the one in front first, and asks of every pixel who
draws it.  A pixel is one of

* the bar at the top, which is Odo's and which nothing covers;
* the frame of a window, which is Odo's too and has the window's name and color;
* a pixel of a window's picture, which is the machine's;
* the ground behind every window.

`owner` answers, and `Draws` says the same as a relation: the window in front that
covers the pixel decides, and nothing of one behind it is seen.  A machine chooses
what its picture holds and never where it is, so it draws nothing outside of it.

A window that is too large for the screen shows the upper left part of its picture.  Every window, with its frame,
is wholly on the screen and below the bar, so a frame is always seen or covered by
another window, never cut off.
-/

namespace Odo.Spec.Windows

/-- The lines of the bar at the top of the screen. -/
def barHeight : Nat := 24

/-- The lines of a frame above its picture, where the window's name is. -/
def titleHeight : Nat := 20

/-- The pixels of a frame at the other three sides of its picture. -/
def edge : Nat := 4

/-- The screen's size in pixels. -/
structure Screen where
  /-- The pixels of a line. -/
  width : Nat
  /-- The lines. -/
  height : Nat
  deriving DecidableEq, Repr

/-- The sizes a screen may have: at least the smallest a display has, and at most
what a guest's screen may be. -/
def Screen.Usable (s : Screen) : Prop :=
  (320 ≤ s.width ∧ s.width ≤ 4096) ∧ 200 ≤ s.height ∧ s.height ≤ 4096

instance (s : Screen) : Decidable s.Usable := inferInstanceAs (Decidable ((_ ∧ _) ∧ _ ∧ _))

/-- Where a picture is on the screen, without its frame. -/
structure Place where
  /-- The column of its first pixel. -/
  x : Nat
  /-- The line of its first pixel. -/
  y : Nat
  /-- The pixels of each line that are shown. -/
  width : Nat
  /-- The lines that are shown. -/
  height : Nat
  deriving DecidableEq, Repr

/-- The pixel is one of the picture's. -/
def Place.Shows (p : Place) (x y : Nat) : Prop :=
  (p.x ≤ x ∧ x < p.x + p.width) ∧ p.y ≤ y ∧ y < p.y + p.height

/-- The pixel is one of the picture's or its frame's. -/
def Place.Covers (p : Place) (x y : Nat) : Prop :=
  (p.x ≤ x + edge ∧ x < p.x + p.width + edge) ∧
    p.y ≤ y + titleHeight ∧ y < p.y + p.height + edge

instance (p : Place) (x y : Nat) : Decidable (p.Shows x y) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ _ ∧ _))

instance (p : Place) (x y : Nat) : Decidable (p.Covers x y) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ _ ∧ _))

/-- The picture and its frame are on the screen, below the bar, and there is a
picture. -/
def Place.Fits (p : Place) (s : Screen) : Prop :=
  (edge ≤ p.x ∧ 0 < p.width ∧ p.x + p.width + edge ≤ s.width) ∧
    barHeight + titleHeight ≤ p.y ∧ 0 < p.height ∧ p.y + p.height + edge ≤ s.height

/-- The place for a picture of `width` by `height` that is wanted at `x` and `y`: the
nearest one that fits, with as much of the picture as does. -/
def Screen.place (s : Screen) (x y width height : Nat) : Place :=
  let w := max 1 (min width (s.width - 2 * edge))
  let h := max 1 (min height (s.height - (barHeight + titleHeight + edge)))
  { x := max edge (min x (s.width - edge - w))
    y := max (barHeight + titleHeight) (min y (s.height - edge - h))
    width := w
    height := h }

/-- A machine's window. -/
structure Window where
  /-- The machine. -/
  machine : Nat
  /-- Where its picture is. -/
  place : Place
  deriving DecidableEq, Repr

/-- Who draws a pixel. -/
inductive Owner where
  /-- Odo's bar. -/
  | bar
  /-- The ground behind the windows. -/
  | ground
  /-- The frame of this machine's window. -/
  | frame (machine : Nat)
  /-- This machine, with the pixel of its picture at `column` and `line`. -/
  | picture (machine column line : Nat)
  deriving DecidableEq, Repr

/-- Who draws a pixel below the bar: the first window that covers it. -/
def among : List Window → Nat → Nat → Owner
  | [], _, _ => .ground
  | w :: rest, x, y =>
    if w.place.Covers x y then
      if w.place.Shows x y then .picture w.machine (x - w.place.x) (y - w.place.y)
      else .frame w.machine
    else among rest x y

/-- Who draws the pixel in column `x` of line `y`, with these windows, the one in
front first. -/
def owner (windows : List Window) (x y : Nat) : Owner :=
  if y < barHeight then .bar else among windows x y

/-- Whether this one draws the pixel, said without an order to look in. -/
def Draws (windows : List Window) (x y : Nat) : Owner → Prop
  | .bar => y < barHeight
  | .ground => barHeight ≤ y ∧ ∀ w ∈ windows, ¬ w.place.Covers x y
  | .frame machine => barHeight ≤ y ∧ ∃ front w behind, windows = front ++ w :: behind ∧
      (∀ f ∈ front, ¬ f.place.Covers x y) ∧ w.machine = machine ∧ w.place.Covers x y ∧
      ¬ w.place.Shows x y
  | .picture machine column line => barHeight ≤ y ∧ ∃ front w behind,
      windows = front ++ w :: behind ∧ (∀ f ∈ front, ¬ f.place.Covers x y) ∧
      w.machine = machine ∧ w.place.Shows x y ∧ x = w.place.x + column ∧ y = w.place.y + line

/-- The same one, `n` pixels to the right: a picture goes on with its next column. -/
def Owner.right : Owner → Nat → Owner
  | .picture machine column line, n => .picture machine (column + n) line
  | other, _ => other

/-- What is on the screen: its size and the windows, the one in front first. -/
structure Desk where
  /-- The screen. -/
  screen : Screen
  /-- The windows. -/
  windows : List Window
  deriving DecidableEq, Repr

/-- What holds of a desk that was built with the steps below: every window fits, and no
machine has two. -/
structure Desk.Kept (d : Desk) : Prop where
  /-- The screen has a size it may have. -/
  usable : d.screen.Usable
  /-- Every window is on the screen. -/
  fits : ∀ w ∈ d.windows, w.place.Fits d.screen
  /-- No machine has two windows. -/
  once : (d.windows.map (·.machine)).Nodup

/-- Closes a machine's window, if it has one. -/
def Desk.close (d : Desk) (machine : Nat) : Desk :=
  { d with windows := d.windows.filter (·.machine != machine) }

/-- Shows a machine's window in front of every other, with a picture of this size
wanted at this place. -/
def Desk.open (d : Desk) (machine x y width height : Nat) : Desk :=
  { d with windows := ⟨machine, d.screen.place x y width height⟩ :: (d.close machine).windows }

/-- Moves a machine's window or changes its size, and leaves it as far in front as it
is. -/
def Desk.move (d : Desk) (machine x y width height : Nat) : Desk :=
  { d with windows := d.windows.map fun w =>
      if w.machine = machine then ⟨machine, d.screen.place x y width height⟩ else w }

/-- Puts a machine's window in front of every other. -/
def Desk.raise (d : Desk) (machine : Nat) : Desk :=
  { d with windows := d.windows.filter (·.machine == machine) ++ (d.close machine).windows }

end Odo.Spec.Windows
