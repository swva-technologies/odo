-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode
import Odo.Spec.Lanes

/-!
# The interrupt distributor: specification

The distributor half of a GICv2 (Arm IHI 0048), as a guest sees it through its
register window.  The CPU interface half is hardware: the guest reads the
virtual one directly, and what it should be offered is `Odo.Spec.Delivery`.

Interrupt numbers 0 to 15 are software-generated (SGI), 16 to 31 are private to
a processor, and 32 upwards are shared.  Each processor has its own copy of the
first 32; `Distributor.bank` says which copy a number means.

| Offset | Register | Fields | Width allowed |
|---|---|---|---|
| `0x000` | `GICD_CTLR` | bit 0 enables forwarding | word |
| `0x004` | `GICD_TYPER` | 4:0 `lines / 32 - 1`, 7:5 `processors - 1` | word |
| `0x008` | `GICD_IIDR` | 11:0 implementer | word |
| `0x100`, `0x180` | set, clear enable | 1 bit an interrupt | word |
| `0x200`, `0x280` | set, clear pending | 1 bit | word |
| `0x300`, `0x380` | set, clear active | 1 bit | word |
| `0x400` | priority | 8 bits | word, byte |
| `0x800` | targets | 8 bits | word, byte |
| `0xc00` | configuration | 2 bits; the upper one means edge | word |
| `0xf00` | `GICD_SGIR` | 3:0 number, 23:16 targets, 25:24 filter | word |
| `0xf10`, `0xf20` | clear, set SGI pending | 8 bits, one a source | word, byte |

Every other offset and width is reserved: it reads zero and ignores writes, and
so does every field of an interrupt the distributor does not have.

Choices the architecture leaves open:

* Every interrupt is in group 0, and the group registers are reserved.
* An SGI is always enabled, and a private interrupt's configuration is fixed.
* A priority has five bits, as many as a list register holds.
* With one processor the target registers read zero, and everything goes to it.
-/

namespace Odo.Spec.Distributor

open Odo.Spec.Decode (Width)
open Odo.Spec.Lanes

/-- What the distributor holds for one interrupt. -/
structure Irq where
  /-- It may be forwarded. -/
  enabled : Bool
  /-- Made pending by an edge or by a write, and not acknowledged since. -/
  latch : Bool
  /-- The level of its input line. -/
  line : Bool
  /-- Acknowledged and not deactivated. -/
  active : Bool
  /-- Its priority; a lower number is more urgent. -/
  priority : Nat
  /-- The processors it may go to, one bit each. -/
  targets : Nat
  /-- It is edge-triggered, not level-sensitive. -/
  edge : Bool
  /-- For an SGI, the processors that sent it, one bit each. -/
  sources : Nat
  deriving DecidableEq, Repr

/-- The distributor.  `irq b n` is copy `b` of interrupt `n`. -/
structure Distributor where
  /-- How many processors it serves, 1 to 8. -/
  processors : Nat
  /-- How many interrupts it has, a multiple of 32. -/
  lines : Nat
  /-- Whether it forwards anything. -/
  enabled : Bool
  /-- The state of every copy of every interrupt. -/
  irq : Nat → Nat → Irq

/-- Whether an interrupt number is a software-generated one. -/
def isSgi (n : Nat) : Bool := decide (n < 16)

/-- Which copy of interrupt `n` processor `cpu` means: its own for the first
32, and the one shared copy above them. -/
def bank (cpu n : Nat) : Nat := if n < 32 then cpu else 0

/-- Interrupt `n` as processor `cpu` sees it. -/
def Distributor.get (s : Distributor) (cpu n : Nat) : Irq := s.irq (bank cpu n) n

/-- Applies `f` to the `count` interrupts from `first`, giving it each one's
position; interrupts that do not exist are skipped. -/
def Distributor.modify (s : Distributor) (cpu first count : Nat) (f : Nat → Irq → Irq) :
    Distributor :=
  let changed (b n : Nat) : Irq :=
    if first ≤ n ∧ n < first + count ∧ n < s.lines ∧ b = bank cpu n then
      f (n - first) (s.irq b n)
    else s.irq b n
  { s with irq := changed }

/-- An interrupt's state after reset. -/
def Irq.reset (n : Nat) : Irq where
  enabled := isSgi n
  latch := false
  line := false
  active := false
  priority := 0
  targets := 0
  edge := isSgi n
  sources := 0

/-- The distributor after reset. -/
def Distributor.reset (processors lines : Nat) : Distributor where
  processors := processors
  lines := lines
  enabled := false
  irq := fun _ n => .reset n

/-- Whether an interrupt is pending.  A level-sensitive one is pending while
its line is up, whatever the latch says. -/
def Irq.pending (i : Irq) (n : Nat) : Bool :=
  if isSgi n then i.sources != 0 else i.latch || (!i.edge && i.line)

/-! ## The register map -/

/-- A register, or the run of per-interrupt fields an access covers: `first` is
the first interrupt, `count` how many. -/
inductive Register where
  /-- `GICD_CTLR`. -/
  | control
  /-- `GICD_TYPER`. -/
  | type
  /-- `GICD_IIDR`. -/
  | implementer
  /-- `GICD_ISENABLER` or, when `set` is false, `GICD_ICENABLER`. -/
  | enable (set : Bool) (first : Nat)
  /-- `GICD_ISPENDR` or `GICD_ICPENDR`. -/
  | pending (set : Bool) (first : Nat)
  /-- `GICD_ISACTIVER` or `GICD_ICACTIVER`. -/
  | active (set : Bool) (first : Nat)
  /-- `GICD_IPRIORITYR`. -/
  | priority (first count : Nat)
  /-- `GICD_ITARGETSR`. -/
  | targets (first count : Nat)
  /-- `GICD_ICFGR`. -/
  | configuration (first : Nat)
  /-- `GICD_SGIR`. -/
  | generate
  /-- `GICD_SPENDSGIR` or `GICD_CPENDSGIR`. -/
  | sgiPending (set : Bool) (first count : Nat)
  deriving DecidableEq, Repr

/-- The registers accessed by words alone. -/
def Register.ofWord? (offset : Nat) : Option Register :=
  if offset = 0x000 then some .control
  else if offset = 0x004 then some .type
  else if offset = 0x008 then some .implementer
  else if offset < 0x100 then none
  else if offset < 0x180 then some (.enable true ((offset - 0x100) * 8))
  else if offset < 0x200 then some (.enable false ((offset - 0x180) * 8))
  else if offset < 0x280 then some (.pending true ((offset - 0x200) * 8))
  else if offset < 0x300 then some (.pending false ((offset - 0x280) * 8))
  else if offset < 0x380 then some (.active true ((offset - 0x300) * 8))
  else if offset < 0x400 then some (.active false ((offset - 0x380) * 8))
  else if 0xc00 ≤ offset ∧ offset < 0xd00 then some (.configuration ((offset - 0xc00) * 4))
  else if offset = 0xf00 then some .generate
  else none

/-- The registers accessed by words or bytes; `count` is the access's bytes. -/
def Register.ofBytes? (offset count : Nat) : Option Register :=
  if 0x400 ≤ offset ∧ offset < 0x800 then some (.priority (offset - 0x400) count)
  else if 0x800 ≤ offset ∧ offset < 0xc00 then some (.targets (offset - 0x800) count)
  else if 0xf10 ≤ offset ∧ offset < 0xf20 then some (.sgiPending false (offset - 0xf10) count)
  else if 0xf20 ≤ offset ∧ offset < 0xf30 then some (.sgiPending true (offset - 0xf20) count)
  else none

/-- The register an access names; `none` if it is reserved. -/
def Register.ofAccess? (offset : Nat) (width : Width) : Option Register :=
  match width with
  | .byte => ofBytes? offset 1
  | .word => if offset % 4 = 0 then (ofWord? offset).or (ofBytes? offset 4) else none
  | _ => none

/-! ## Reading -/

/-- One field of each of the `count` interrupts from `first`; an interrupt that
does not exist reads zero. -/
def Distributor.readFields (s : Distributor) (cpu bits first count : Nat)
    (f : Nat → Irq → Nat) : Nat :=
  pack bits count fun i =>
    if first + i < s.lines then f (first + i) (s.get cpu (first + i)) else 0

/-- What processor `cpu` reads from a register. -/
def Distributor.readRegister (s : Distributor) (cpu : Nat) : Register → Nat
  | .control => s.enabled.toNat
  | .type => (s.lines / 32 - 1) % 32 + 32 * ((s.processors - 1) % 8)
  | .implementer => 0x43b
  | .enable _ first => s.readFields cpu 1 first 32 fun _ i => i.enabled.toNat
  | .pending _ first => s.readFields cpu 1 first 32 fun n i => (i.pending n).toNat
  | .active _ first => s.readFields cpu 1 first 32 fun _ i => i.active.toNat
  | .priority first count => s.readFields cpu 8 first count fun _ i => i.priority
  | .targets first count => s.readFields cpu 8 first count fun n i =>
      if s.processors = 1 then 0 else if n < 32 then 2 ^ cpu else i.targets
  | .configuration first => s.readFields cpu 2 first 16 fun _ i => if i.edge then 2 else 0
  | .generate => 0
  | .sgiPending _ first count => s.readFields cpu 8 first count fun _ i => i.sources

/-- What processor `cpu` reads at an offset. -/
def Distributor.read (s : Distributor) (cpu offset : Nat) (width : Width) : Nat :=
  match Register.ofAccess? offset width with
  | none => 0
  | some r => s.readRegister cpu r

/-! ## Writing -/

/-- The mask of processors that exist. -/
def Distributor.everyone (s : Distributor) : Nat := 2 ^ s.processors - 1

/-- The processors a write to `GICD_SGIR` names: a list, everyone but the
sender, or the sender. -/
def Distributor.sgiTargets (s : Distributor) (cpu value : Nat) : Nat :=
  match lane 2 (value / 2 ^ 24) 0 with
  | 0 => lane 8 (value / 2 ^ 16) 0 &&& s.everyone
  | 1 => s.everyone ^^^ (2 ^ cpu &&& s.everyone)
  | 2 => 2 ^ cpu &&& s.everyone
  | _ => 0

/-- Processor `cpu` sends SGI `n` to each processor in `targets`. -/
def Distributor.send (s : Distributor) (cpu n targets : Nat) : Distributor :=
  { s with irq := fun b m =>
      if m = n ∧ n < 16 ∧ targets.testBit b then
        { s.irq b m with sources := (s.irq b m).sources ||| (2 ^ cpu &&& s.everyone) }
      else s.irq b m }

/-- What a write to a per-interrupt register does to interrupt `n` when its
field reads `v`. -/
def Register.apply (everyone processors : Nat) (r : Register) (n v : Nat) (i : Irq) : Irq :=
  match r with
  | .enable set _ => if v = 1 ∧ ¬ isSgi n then { i with enabled := set } else i
  | .pending set _ => if v = 1 ∧ ¬ isSgi n then { i with latch := set } else i
  | .active set _ => if v = 1 then { i with active := set } else i
  | .priority _ _ => { i with priority := v / 8 * 8 }
  | .targets _ _ => if 32 ≤ n ∧ processors ≠ 1 then { i with targets := v &&& everyone } else i
  | .configuration _ => if 32 ≤ n then { i with edge := decide (2 ≤ v) } else i
  | .sgiPending set _ _ =>
    let named := v &&& everyone
    { i with sources := if set then i.sources ||| named else i.sources ^^^ (i.sources &&& named) }
  | .control | .type | .implementer | .generate => i

/-- The interrupts a register has fields for: the first, how many, and the bits
of one field. -/
def Register.span : Register → Nat × Nat × Nat
  | .enable _ first | .pending _ first | .active _ first => (first, 32, 1)
  | .priority first count | .targets first count | .sgiPending _ first count => (first, count, 8)
  | .configuration first => (first, 16, 2)
  | .control | .type | .implementer | .generate => (0, 0, 0)

/-- Processor `cpu` writes a register. -/
def Distributor.writeRegister (s : Distributor) (cpu value : Nat) (r : Register) : Distributor :=
  match r with
  | .control => { s with enabled := decide (value % 2 = 1) }
  | .type | .implementer => s
  | .generate => s.send cpu (value % 16) (s.sgiTargets cpu value)
  | r =>
    let (first, count, bits) := r.span
    s.modify cpu first count fun k => r.apply s.everyone s.processors (first + k) (lane bits value k)

/-- Processor `cpu` writes at an offset. -/
def Distributor.write (s : Distributor) (cpu offset : Nat) (width : Width) (value : Nat) :
    Distributor :=
  match Register.ofAccess? offset width with
  | none => s
  | some r => s.writeRegister cpu value r

/-! ## Events that are not register accesses -/

/-- A device moves interrupt `n`'s line.  An edge-triggered interrupt latches
its rise. -/
def Distributor.setLine (s : Distributor) (cpu n : Nat) (level : Bool) : Distributor :=
  s.modify cpu n 1 fun _ i =>
    { i with line := level, latch := i.latch || (i.edge && level && !i.line) }

/-- Processor `cpu` acknowledged interrupt `n`, sent by `source` if it is an
SGI: it is active, and no longer latched. -/
def Distributor.acknowledged (s : Distributor) (cpu n source : Nat) : Distributor :=
  s.modify cpu n 1 fun _ i =>
    { i with
      active := true
      latch := false
      sources := i.sources ^^^ (i.sources &&& 2 ^ source) }

/-- Processor `cpu` deactivated interrupt `n`. -/
def Distributor.deactivated (s : Distributor) (cpu n : Nat) : Distributor :=
  s.modify cpu n 1 fun _ i => { i with active := false }

/-! ## What holds -/

/-- `modify`, seen through `get`. -/
theorem get_modify (s : Distributor) (cpu first count : Nat) (f : Nat → Irq → Irq) (c n : Nat) :
    (s.modify cpu first count f).get c n =
      if first ≤ n ∧ n < first + count ∧ n < s.lines ∧ bank c n = bank cpu n then
        f (n - first) (s.get c n)
      else s.get c n := rfl

/-- A reserved access reads zero. -/
theorem read_reserved {offset : Nat} {width : Width} (h : Register.ofAccess? offset width = none)
    (s : Distributor) (cpu : Nat) : s.read cpu offset width = 0 := by
  simp only [Distributor.read, h]

/-- A reserved access writes nothing. -/
theorem write_reserved {offset : Nat} {width : Width} (h : Register.ofAccess? offset width = none)
    (s : Distributor) (cpu value : Nat) : s.write cpu offset width value = s := by
  simp only [Distributor.write, h]

/-- An interrupt the distributor does not have cannot be changed by a write to
a per-interrupt register. -/
theorem writeRegister_absent (s : Distributor) (cpu value : Nat) (r : Register) (c n : Nat)
    (hr : r ≠ .generate) (hn : s.lines ≤ n) :
    (s.writeRegister cpu value r).get c n = s.get c n := by
  cases r <;> first
    | rfl
    | exact absurd rfl hr
    | (simp only [Distributor.writeRegister, get_modify]
       rw [ite_eq_right (by omega)])

/-- One processor's writes do not change another's private interrupts, except
by sending it an SGI. -/
theorem writeRegister_private (s : Distributor) (cpu value : Nat) (r : Register) {c n : Nat}
    (hr : r ≠ .generate) (hc : c ≠ cpu) (hn : n < 32) :
    (s.writeRegister cpu value r).get c n = s.get c n := by
  have hb : bank c n ≠ bank cpu n := by simp only [bank, hn, ite_true]; exact hc
  cases r <;> first
    | rfl
    | exact absurd rfl hr
    | (simp only [Distributor.writeRegister, get_modify]
       rw [ite_eq_right fun h => hb h.2.2.2])

/-- Sending an SGI changes nothing but who sent it. -/
theorem send_frame (s : Distributor) (cpu n targets c m : Nat) :
    { (s.send cpu n targets).get c m with sources := (s.get c m).sources } = s.get c m := by
  simp only [Distributor.send, Distributor.get]
  split <;> rfl

/-- A processor receives an SGI exactly when the write named it: afterwards the
sender is among its sources. -/
theorem send_received (s : Distributor) {cpu n targets c : Nat} (hn : n < 16)
    (ht : targets.testBit c = true) (hs : cpu < s.processors) :
    ((s.send cpu n targets).get c n).pending n = true := by
  have hb : bank c n = c := by simp only [bank]; rw [ite_eq_left (by omega)]
  have he : 2 ^ cpu &&& s.everyone = 2 ^ cpu := by
    rw [Distributor.everyone, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  simp only [Irq.pending, isSgi, hn, decide_true, ite_true, Distributor.send, Distributor.get, hb,
    ht, and_self, he, bne_iff_ne, ne_eq]
  intro h
  have := congrArg (Nat.testBit · cpu) h
  simp at this

/-- Writing a set or clear enable register, seen by reading the enables back:
each bit written as 1 takes the register's value, and each written as 0 keeps
its own.  SGIs stay as they are. -/
theorem enable_readback (s : Distributor) (cpu value first k : Nat) (set set' : Bool)
    (hk : k < 32) (hl : first + k < s.lines) :
    lane 1 ((s.writeRegister cpu value (.enable set first)).readRegister cpu
        (.enable set' first)) k =
      if lane 1 value k = 1 ∧ ¬ isSgi (first + k) then set.toNat
      else (s.get cpu (first + k)).enabled.toNat := by
  have hm : ∀ b : Bool, b.toNat % 2 ^ 1 = b.toNat := by decide
  simp only [Distributor.readRegister, Distributor.readFields]
  rw [lane_pack 1 32 k _ hk]
  have hlines : (s.writeRegister cpu value (.enable set first)).lines = s.lines := rfl
  simp only [hlines, hl, ite_true, hm]
  simp only [Distributor.writeRegister, Register.span, get_modify]
  rw [ite_eq_left ⟨by omega, by omega, hl, trivial⟩]
  simp only [Nat.add_sub_cancel_left, Register.apply]
  split <;> rfl

/-- What every reachable state keeps of interrupt `n`: a priority of five bits
(7:3), targets and senders that exist, and an SGI that is enabled. -/
structure Irq.WellFormed (processors n : Nat) (i : Irq) : Prop where
  /-- The low three bits are clear. -/
  priorityStep : i.priority % 8 = 0
  /-- It fits its register field. -/
  priorityRange : i.priority < 256
  /-- Targets are processors that exist. -/
  targets : i.targets < 2 ^ processors
  /-- So are the senders of an SGI. -/
  sources : i.sources < 2 ^ processors
  /-- An SGI is enabled. -/
  sgiEnabled : isSgi n = true → i.enabled = true

/-- Every copy of every interrupt is well formed. -/
def Distributor.WellFormed (s : Distributor) : Prop :=
  ∀ b n, (s.irq b n).WellFormed s.processors n

/-- The mask of existing processors confines a value to them. -/
theorem and_everyone_lt (s : Distributor) (v : Nat) : v &&& s.everyone < 2 ^ s.processors :=
  Nat.and_lt_two_pow v (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

/-- After reset. -/
theorem reset_wellFormed (processors lines : Nat) :
    (Distributor.reset processors lines).WellFormed := fun _ _ =>
  ⟨rfl, Nat.zero_lt_succ _, Nat.two_pow_pos _, Nat.two_pow_pos _, id⟩

/-- A change that keeps each interrupt well formed keeps the distributor so. -/
theorem modify_wellFormed {s : Distributor} (wf : s.WellFormed) {cpu first count : Nat}
    {f : Nat → Irq → Irq}
    (hf : ∀ k i, i.WellFormed s.processors (first + k) →
      (f k i).WellFormed s.processors (first + k)) :
    (s.modify cpu first count f).WellFormed := by
  intro b n
  simp only [Distributor.modify]
  split
  · rename_i h
    have hn : first + (n - first) = n := by omega
    have := hf (n - first) (s.irq b n) (by rw [hn]; exact wf b n)
    rwa [hn] at this
  · exact wf b n

/-- What a register write does to one interrupt keeps it well formed. -/
theorem apply_wellFormed (s : Distributor) (r : Register) (n : Nat) {v : Nat} {i : Irq}
    (hv : v < 256) (wf : i.WellFormed s.processors n) :
    (r.apply s.everyone s.processors n v i).WellFormed s.processors n := by
  obtain ⟨hp, hr, ht, hs, he⟩ := wf
  cases r <;> simp only [Register.apply]
  case priority => exact ⟨by simp only; omega, by simp only; omega, ht, hs, he⟩
  case enable =>
    split
    · rename_i h; exact ⟨hp, hr, ht, hs, fun h' => absurd h' h.2⟩
    · exact ⟨hp, hr, ht, hs, he⟩
  case targets =>
    split
    · exact ⟨hp, hr, and_everyone_lt s v, hs, he⟩
    · exact ⟨hp, hr, ht, hs, he⟩
  case sgiPending set _ _ =>
    refine ⟨hp, hr, ht, ?_, he⟩
    simp only
    split
    · exact Nat.or_lt_two_pow hs (and_everyone_lt s v)
    · exact Nat.xor_lt_two_pow hs (Nat.and_lt_two_pow _ (and_everyone_lt s v))
  all_goals first
    | exact ⟨hp, hr, ht, hs, he⟩
    | (split <;> exact ⟨hp, hr, ht, hs, he⟩)

/-- No write a guest makes, to any offset with any value, breaks the state. -/
theorem write_wellFormed {s : Distributor} (wf : s.WellFormed) (cpu offset : Nat) (width : Width)
    (value : Nat) : (s.write cpu offset width value).WellFormed := by
  have narrow : ∀ bits, bits ≤ 8 → ∀ k, lane bits value k < 256 := fun bits hb k =>
    Nat.lt_of_lt_of_le (lane_lt bits value k) (Nat.pow_le_pow_right (by decide) hb)
  unfold Distributor.write
  split
  · exact wf
  · rename_i r _
    cases r <;> simp only [Distributor.writeRegister, Register.span]
    case generate =>
      intro b n
      obtain ⟨hp, hr, ht, hs, he⟩ := wf b n
      simp only [Distributor.send]
      split
      · exact ⟨hp, hr, ht, Nat.or_lt_two_pow hs (and_everyone_lt s _), he⟩
      · exact ⟨hp, hr, ht, hs, he⟩
    all_goals first
      | exact wf
      | exact modify_wellFormed wf fun k i hi =>
          apply_wellFormed s _ _ (narrow _ (by decide) k) hi

/-- Nor does a device or an acknowledgement. -/
theorem events_wellFormed {s : Distributor} (wf : s.WellFormed) (cpu n source : Nat)
    (level : Bool) :
    (s.setLine cpu n level).WellFormed ∧ (s.acknowledged cpu n source).WellFormed ∧
      (s.deactivated cpu n).WellFormed := by
  refine ⟨?_, ?_, ?_⟩ <;> refine modify_wellFormed wf fun k i ⟨hp, hr, ht, hs, he⟩ => ?_
  · exact ⟨hp, hr, ht, hs, he⟩
  · exact ⟨hp, hr, ht, Nat.xor_lt_two_pow hs (Nat.lt_of_le_of_lt Nat.and_le_left hs), he⟩
  · exact ⟨hp, hr, ht, hs, he⟩

end Odo.Spec.Distributor
