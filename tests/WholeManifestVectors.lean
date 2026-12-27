-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Spec
import tests.WordVectors

/-!
# Whole manifests

A manifest that is well formed, one more for every reason to refuse one, and the
first with each of its words changed.  The build checks that each reason is
given to the manifest made for it.  `main` prints them all with the
specification's answers, for `rust/odo-core-image`, which gives them to the
validator.
-/

open Odo.Spec.Manifest

namespace WholeManifestVectors

/-- The words of a manifest. -/
def encode (m : Manifest) : List UInt64 :=
  let run := fun r : Run => [r.core, r.priority, r.budget, r.period]
  let tables := [
    m.domains.map fun d => [d.label, d.reach],
    m.images.map fun i => [i.item, i.hash0, i.hash1, i.hash2, i.hash3],
    m.programs.map fun p => [p.domain, p.image] ++ run p.run,
    m.machines.map fun k => [k.monitor, k.image, k.flags],
    m.vcpus.map fun v => v.machine :: run v.run,
    m.regions.map fun r => [r.base, r.length, r.use, r.guest, r.owner],
    m.shares.map fun s => [s.region, s.program, s.write],
    m.interrupts.map fun i => [i.number, i.guest, i.owner],
    m.channels.map fun c => [c.source, c.target, c.signal],
    m.desktops.map fun d => [d.screen, d.input],
    m.windows.map fun w =>
      [w.machine, w.pictures, w.name0, w.name1, w.color, w.width, w.height, w.slots, w.hears]]
  magic :: (tables.map fun t => .ofNat t.length) ++ (tables.flatMap List.flatten)

/-- Half a name, from its characters. -/
def half (characters : String) : UInt64 :=
  characters.foldr (fun c rest => rest * 256 + .ofNat c.toNat) 0

/-- Red's window: two pictures of 64 by 16, a page each, and the keyboard. -/
def red : Window := ⟨0, 7, half "red", 0, 0xff0000, 64, 16, 2, 1⟩

/-- Blue's, whose name has every character it can. -/
def blue : Window := ⟨1, 8, half "blue-wor", half "kstation", 0xff, 32, 32, 2, 0⟩

/-- Two machines with no flow between them, red (domain 1) and blue (domain 2).
A clock every program may read is below both and a console is above both.  Red
has a disk service of its own, which sees only the pool red shares with it.  The
console draws the screen and the clock hears the keyboard, for red alone. -/
def base : Manifest where
  domains := [⟨0, 0b1111⟩, ⟨1, 0b1010⟩, ⟨2, 0b1100⟩, ⟨3, 0b1000⟩]
  images := [⟨1, 11, 12, 13, 14⟩, ⟨2, 21, 22, 23, 24⟩, ⟨4, 41, 42, 43, 44⟩]
  programs := [⟨0, 0, ⟨0, 200, 1, 100⟩⟩, ⟨1, 0, ⟨1, 100, 1, 10⟩⟩, ⟨2, 0, ⟨2, 100, 1, 10⟩⟩,
    ⟨3, 0, ⟨0, 50, 1, 100⟩⟩, ⟨1, 0, ⟨1, 120, 1, 20⟩⟩]
  machines := [⟨1, 1, 0⟩, ⟨2, 2, 3⟩]
  vcpus := [⟨0, ⟨1, 90, 2, 10⟩⟩, ⟨0, ⟨3, 90, 10, 10⟩⟩, ⟨1, ⟨2, 90, 1, 3⟩⟩]
  regions := [⟨0x1000, 0x1000, 1, 0, 0⟩, ⟨0x2000, 0x3000, 0, 1, 0⟩, ⟨0x5000, 0x1000, 1, 1, 0⟩,
    ⟨0x8000, 0x4000, 0, 1, 1⟩, ⟨0x10000, 0x1000, 2, 0, 3⟩, ⟨0x11000, 0x1000, 3, 0, 4⟩,
    ⟨0x12000, 0x1000, 2, 1, 1⟩, ⟨0x13000, 0x2000, 1, 0, 1⟩, ⟨0x15000, 0x2000, 1, 0, 2⟩]
  shares := [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨2, 4, 1⟩, ⟨7, 3, 0⟩, ⟨8, 3, 0⟩]
  interrupts := [⟨33, 0, 3⟩, ⟨40, 0, 4⟩, ⟨41, 1, 1⟩]
  channels := [⟨0, 1, 1⟩, ⟨1, 3, 1⟩, ⟨1, 4, 0⟩, ⟨2, 3, 1⟩]
  desktops := [⟨3, 0⟩]
  windows := [red, blue]

/-- `base` with another window for red. -/
def redder (w : Window) : Manifest := { base with windows := base.windows.set 0 w }

/-- For each refusal, `base` with one relation broken. -/
def refused : List (Refusal × Manifest) := [
  -- A table too long.
  (.layout, { base with domains := .replicate 33 ⟨0, 0⟩ }),
  -- A fifth label.
  (.label, { base with domains := base.domains.set 3 ⟨4, 0b1000⟩ }),
  -- Red says that it may tell blue.
  (.forbiddenFlow, { base with domains := base.domains.set 1 ⟨1, 0b1110⟩ }),
  -- The console's domain may learn from red, and red does not say so.
  (.undeclaredFlow, { base with domains := base.domains.set 1 ⟨1, 0b0010⟩ }),
  -- One item, two images.
  (.imageItem, { base with images := base.images.set 1 ⟨1, 21, 22, 23, 24⟩ }),
  -- A flow to a fifth domain.
  (.noSuchDomain, { base with domains := base.domains.set 3 ⟨3, 0b11000⟩ }),
  -- A program of a fifth domain.
  (.noSuchDomain, { base with programs := base.programs.set 3 ⟨4, 0, ⟨0, 50, 1, 100⟩⟩ }),
  (.noSuchImage, { base with machines := base.machines.set 1 ⟨2, 3, 3⟩ }),
  (.noSuchProgram, { base with interrupts := base.interrupts.set 0 ⟨33, 0, 5⟩ }),
  (.noSuchMachine, { base with vcpus := base.vcpus.set 2 ⟨2, ⟨2, 90, 1, 3⟩⟩ }),
  (.noSuchRegion, { base with shares := base.shares.set 4 ⟨9, 3, 0⟩ }),
  -- A fifth core.
  (.placement, { base with vcpus := base.vcpus.set 2 ⟨1, ⟨4, 90, 1, 3⟩⟩ }),
  -- A budget longer than its period.
  (.budget, { base with vcpus := base.vcpus.set 2 ⟨1, ⟨2, 90, 4, 3⟩⟩ }),
  -- All of a core on which a program has a tenth.
  (.overcommitted, { base with vcpus := base.vcpus.set 2 ⟨1, ⟨2, 90, 3, 3⟩⟩ }),
  -- Red's monitor for both machines.
  (.monitorShared, { base with machines := base.machines.set 1 ⟨1, 2, 3⟩ }),
  -- A third flag.
  (.field, { base with machines := base.machines.set 1 ⟨2, 2, 4⟩ }),
  -- Half a page.
  (.regionShape, { base with regions := base.regions.set 3 ⟨0x8000, 0x3800, 0, 1, 1⟩ }),
  -- Red's memory runs into its pool.
  (.regionOverlap, { base with regions := base.regions.set 1 ⟨0x2000, 0x4000, 0, 1, 0⟩ }),
  -- The device that masters the bus, given to blue.
  (.busMaster, { base with regions := base.regions.set 6 ⟨0x12000, 0x1000, 3, 1, 1⟩ }),
  (.repeated, { base with shares := base.shares.set 1 ⟨0, 1, 0⟩ }),
  -- Red's private memory, shown to its disk service.
  (.notShareable, { base with shares := base.shares.set 2 ⟨1, 4, 1⟩ }),
  -- A device's registers, shared.
  (.notShareable, { base with shares := base.shares.set 2 ⟨5, 1, 0⟩ }),
  -- Red's pool, shown to blue's monitor.
  (.shareAgainstFlow, { base with shares := base.shares.set 2 ⟨2, 2, 0⟩ }),
  -- Red writes what every program reads.
  (.shareAgainstFlow, { base with shares := base.shares.set 0 ⟨0, 1, 1⟩ }),
  -- A core's own timer.
  (.interruptNumber, { base with interrupts := base.interrupts.set 0 ⟨27, 0, 3⟩ }),
  (.interruptShared, { base with interrupts := base.interrupts.set 2 ⟨40, 1, 1⟩ }),
  (.channelToItself, { base with channels := base.channels.set 2 ⟨1, 1, 0⟩ }),
  -- Red signals blue.
  (.channelAgainstFlow, { base with channels := base.channels.set 1 ⟨1, 2, 1⟩ }),
  -- Red calls the console, whose answer would come back.
  (.channelAgainstFlow, { base with channels := base.channels.set 1 ⟨1, 3, 0⟩ }),
  -- The console sees every picture and hears every key.
  (.oneService, { base with desktops := [⟨3, 3⟩] }),
  (.noSuchProgram, { base with desktops := [⟨5, 0⟩] }),
  (.noDesktop, { base with desktops := [] }),
  -- Two screens.
  (.layout, { base with desktops := [⟨3, 0⟩, ⟨3, 0⟩] }),
  -- No name, a space, and a character after the end.
  (.windowName, redder { red with name0 := 0 }),
  (.windowName, redder { red with name0 := half "red " }),
  (.windowName, redder { red with name1 := half "x" }),
  -- Red's monitor is to draw the screen, blue's window on it.
  (.windowAgainstFlow, { base with desktops := [⟨1, 0⟩] }),
  -- The console hears the keyboard and may not tell red.
  (.windowAgainstFlow, { base with desktops := [⟨4, 3⟩], windows := [red] }),
  -- Red's private memory, then the pool red itself holds, then blue's pictures.
  (.pictureRegion, redder { red with pictures := 1 }),
  (.pictureRegion, redder { red with pictures := 2 }),
  (.pictureRegion, redder { red with pictures := 8 }),
  (.noSuchRegion, redder { red with pictures := 9 }),
  (.windowSize, redder { red with height := 0 }),
  (.windowSize, redder { red with slots := 17 }),
  -- A third slot, then a line that starts a second page.
  (.pictureRoom, redder { red with slots := 3 }),
  (.pictureRoom, redder { red with height := 17 }),
  -- Two windows for blue.
  (.repeated, redder { red with machine := 1, pictures := 8 }),
  -- A color of more than three bytes, and a machine that hears twice.
  (.field, redder { red with color := 0x1ff0000 }),
  (.field, redder { red with hears := 2 }),
  (.noSuchMachine, { base with windows := [red, { blue with machine := 2 }] }),
  -- Blue's window under red's name and color.
  (.windowsAlike, redder { red with name0 := blue.name0, name1 := blue.name1,
                                    color := blue.color }),
  -- Two machines of one domain, one region for both pictures.
  (.windowsAlike, { base with
    machines := [⟨1, 1, 0⟩, ⟨4, 2, 3⟩]
    windows := [red, { blue with pictures := 7 }] })]

/-- The refusal, if the words are refused. -/
def refusal? (words : List UInt64) : Option Refusal :=
  match read words with
  | .ok _ => none
  | .error r => some r

-- The words of `base` are read back as `base`.
#guard (read (encode base)).toOption = some base
-- Each manifest is refused for the reason it was made for.
#guard refused.all fun (r, m) => refusal? (encode m) = some r
-- There is one for every reason.
#guard (List.range 33).all fun i => refused.any fun (r, _) => r.code = i + 1

/-- Prints a manifest: its refusal by name and by code, or `ok 0`, then its
words. -/
def whole (words : List UInt64) : IO Unit :=
  let (name, code) := match refusal? words with
    | none => ("ok", 0)
    | some r => (((reprStr r).splitOn ".").getLast!, r.code)
  IO.println (" ".intercalate ([name, toString code] ++ words.map toString))

end WholeManifestVectors

open WholeManifestVectors in
/-- Entry point.  After the whole manifests come changes to the first: a code,
the number of words that are left, a word's position and its new value. -/
def main : IO Unit := do
  let words := encode base
  whole words
  for (_, m) in refused do whole (encode m)
  IO.println "changes"
  let change := fun (length i : Nat) (value : UInt64) =>
    let changed := (words ++ [0, 0]).set i value |>.take length
    IO.println s!"{((refusal? changed).map Refusal.code).getD 0} {length} {i} {value}"
  for length in List.range (words.length + 3) do change length 0 magic
  for i in List.range words.length do
    let w := words.getD i 0
    for value in WordVectors.edges ++ [w - 1, w + 1, w ^^^ 4, w ^^^ 8, 32, 64, 128, 256, 512,
        w ^^^ 0x100000000] do
      change words.length i value
