-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Cada
import LeanGz
import LeanSha256
import Odo
import Odo.System

/-!
# Theorem surface

The statement of every theorem `docs/CLAIM_EVIDENCE_INDEX.md` cites, restated
here and discharged by the theorem itself.  Renaming, deleting or weakening a
cited theorem fails this module's build, so a public claim cannot outlive its
evidence.  Statements are spelled out in terms of addresses where they can
be, so weakening a definition they rest on fails too.
-/

open Odo Odo.Spec.GuestMem

-- Error codes are distinct.
example {a b : OdoError} (h : a.code = b.code) : a = b := OdoError.code_injective h

-- A validated region is the one asked for: non-empty, aligned, in range.
example {base : Ipa} {size : UInt64} {r : Region} (h : Region.mk? base size = .ok r) :
    r.base = base ∧ r.size = size ∧ 0 < size.toNat ∧ base.toNat % 4096 = 0 ∧
      size.toNat % 4096 = 0 ∧ base.toNat + size.toNat < 2 ^ 64 := Region.mk?_ok h

-- A guest address lies in at most one region of a disjoint map.
example {rs : List Region} (hd : Disjoint rs) {i j : Nat} {r s : Region} {a : Ipa}
    (hi : rs[i]? = some r) (hj : rs[j]? = some s)
    (hr : r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size.toNat)
    (hs : s.base.toNat ≤ a.toNat ∧ a.toNat < s.base.toNat + s.size.toNat) : i = j :=
  hd.address_unique hi hj hr hs

-- The empty map is disjoint, and inserting keeps it so.
example : Disjoint [] := List.Pairwise.nil
example {rs rs' : List Region} {r : Region} (hd : Disjoint rs) (h : insert rs r = .ok rs') :
    Disjoint rs' := insert_preserves_disjoint hd h

-- The decoder that runs answers as the specification does, on every syndrome.
example (esr : UInt64) : Refinement.Decode.unpack (Core.Decode.decode esr) =
    Spec.Decode.decode esr := Refinement.Decode.decode_eq_spec esr

-- It ignores every bit the specification does not name, 63:32 among them.
example (esr : UInt64) : Core.Decode.decode (esr &&& 0xfdffc1ff) = Core.Decode.decode esr :=
  Refinement.Decode.decode_ignores esr

-- A decoded access names one of the 32 registers.
example {esr : UInt64} {d : Spec.Decode.DataAbort} {a : Spec.Decode.Access}
    (h : Spec.Decode.decode esr = some d) (ha : d.access = some a) : a.register < 32 :=
  Spec.Decode.decode_register_lt h ha

-- What a load leaves in its register is the specification's, for every value.
example (a : Spec.Decode.Access) (value : UInt64) :
    Core.Decode.loaded (Refinement.Decode.sizeWord a.width) (if a.signExtend then 1 else 0)
      (if a.wide then 1 else 0) value = a.loaded value :=
  Refinement.Decode.loaded_eq_spec a value

-- The development console answers as its specification does, at every offset, and a guest
-- that waits for room on it never waits.
example (offset : UInt64) : (Core.Console.read offset).toNat =
    Spec.Console.read offset.toNat := Refinement.Console.read_eq_spec offset
example (offset value : UInt64) : Refinement.Console.sent (Core.Console.write offset value) =
    Spec.Console.write offset.toNat value.toNat := Refinement.Console.write_eq_spec offset value
example : Spec.Console.idle.testBit 5 = false ∧ Spec.Console.idle.testBit 3 = false :=
  Spec.Console.never_waits

-- Every exception class has the kind that lists it, and `unknown` otherwise.
example (c : Fin 64) (k : Spec.Exit.Kind) (h : k ≠ .unknown) :
    Spec.Exit.Kind.ofClass c = k ↔ c.val ∈ k.classes := Spec.Exit.Kind.ofClass_eq_iff c k h
example (c : Fin 64) : Spec.Exit.Kind.ofClass c = .unknown ↔
    ∀ k : Spec.Exit.Kind, c.val ∉ k.classes := Spec.Exit.Kind.ofClass_unknown_iff c

-- A debug exit belongs to a debugged VM, and being debugged changes no other.
example (b : Bool) (esr : UInt64) : Spec.Exit.kindOf b esr = .debug ↔
    b = true ∧ Spec.Decode.field esr 26 6 ∈ Spec.Exit.Kind.classes .debug :=
  Spec.Exit.kindOf_eq_debug_iff b esr
example (b : Bool) (esr : UInt64) (k : Spec.Exit.Kind) (hd : k ≠ .debug) (hu : k ≠ .unknown) :
    Spec.Exit.kindOf b esr = k ↔ Spec.Exit.Kind.ofClass (Spec.Decode.field esr 26 6) = k :=
  Spec.Exit.kindOf_eq_iff b esr k hd hu

-- The data-abort decoder answers exactly the exits of that kind.
example (b : Bool) (esr : UInt64) :
    (Spec.Decode.decode esr).isSome ↔ Spec.Exit.kindOf b esr = .dataAbort :=
  Spec.Exit.decode_isSome_iff b esr

-- The core that runs names every exit as the specification does.
example (esr debugged : UInt64) :
    Refinement.Exit.unpack (Core.Decode.exit esr debugged) =
      (Spec.Exit.kindOf (debugged != 0) esr, (Spec.Exit.kindOf (debugged != 0) esr).handler,
        Spec.Exit.advance esr) := Refinement.Exit.exit_eq_spec esr debugged

-- Adding a region keeps the address map well formed.
example {m m' : Spec.MemoryMap.Map} {use : Spec.MemoryMap.Use} {base : Ipa} {size : UInt64}
    (wf : Spec.MemoryMap.WellFormed m) (h : Spec.MemoryMap.add m use base size = .ok m') :
    Spec.MemoryMap.WellFormed m' := Spec.MemoryMap.add_wellFormed wf h

-- An accepted access lies wholly in one region that allows it; nothing wraps.
example {m : Spec.MemoryMap.Map} (wf : Spec.MemoryMap.WellFormed m) {a : Ipa}
    {width : Spec.Decode.Width} {write : Bool} {p : Spec.MemoryMap.Place}
    (h : Spec.MemoryMap.resolve m a width write = .ok p) :
    ∃ e, m[p.index]? = some e ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + width.bytes ≤ e.region.size.toNat ∧ a.toNat + width.bytes < 2 ^ 64 ∧
      (write = true → e.use ≠ .rom) := Spec.MemoryMap.resolve_in_bounds wf h

-- An accepted buffer lies wholly in one region of RAM.
example {m : Spec.MemoryMap.Map} (wf : Spec.MemoryMap.WellFormed m) {a : Ipa} {length : Nat}
    {p : Spec.MemoryMap.Place} (h : Spec.MemoryMap.resolveRam m a length = .ok p) :
    ∃ e, m[p.index]? = some e ∧ e.use = .ram ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + length ≤ e.region.size.toNat ∧ a.toNat + length < 2 ^ 64 :=
  Spec.MemoryMap.resolveRam_in_bounds wf h

-- A table built by `append` stays ordered, and so well formed.
example {m m' : Spec.MemoryMap.Map} {use : Spec.MemoryMap.Use} {base : Ipa} {size : UInt64}
    (o : Spec.MemoryMap.Ordered m) (h : Spec.MemoryMap.append m use base size = .ok m') :
    Spec.MemoryMap.Ordered m' ∧ Spec.MemoryMap.WellFormed m' :=
  ⟨Spec.MemoryMap.append_ordered o h, (Spec.MemoryMap.append_ordered o h).wellFormed⟩

-- The core builds the tables the specification does.
example (m : Spec.MemoryMap.Map) (use : Spec.MemoryMap.Use) (limit base size : UInt64)
    (hl : limit.toNat = Spec.MemoryMap.limit m) :
    match Spec.MemoryMap.append m use ⟨base⟩ size with
    | .ok m' => 4096 ≤ (Core.MemoryMap.append limit base size).toNat ∧
        (Core.MemoryMap.append limit base size).toNat = Spec.MemoryMap.limit m'
    | .error e => (Core.MemoryMap.append limit base size).toNat = e.code.toNat :=
  Refinement.MemoryMap.append_eq_spec m use limit base size hl

-- The search and the core together answer an access as the specification does,
-- and what they accept lies wholly in one region that allows it.
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (table.map Refinement.MemoryMap.Line.entry))
    (hcap : table.length < 65536) (address : UInt64) (width : Spec.Decode.Width) (write : Bool) :
    Refinement.MemoryMap.ask table address (fun l => Core.MemoryMap.access address l.base l.size
        l.use (Refinement.MemoryMap.accessWord width write)) =
      Spec.MemoryMap.resolve (table.map Refinement.MemoryMap.Line.entry) ⟨address⟩ width write :=
  Refinement.MemoryMap.access_eq_spec o hcap address width write
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (table.map Refinement.MemoryMap.Line.entry))
    (hcap : table.length < 65536) {address : UInt64} {width : Spec.Decode.Width} {write : Bool}
    {p : Spec.MemoryMap.Place}
    (h : Refinement.MemoryMap.ask table address (fun l => Core.MemoryMap.access address l.base
      l.size l.use (Refinement.MemoryMap.accessWord width write)) = .ok p) :
    ∃ l, table[p.index]? = some l ∧ l.base.toNat + p.offset = address.toNat ∧
      p.offset + width.bytes ≤ l.size.toNat ∧
      (write = true → Refinement.MemoryMap.useOf l.use ≠ .rom) :=
  Refinement.MemoryMap.access_in_bounds o hcap h

-- Likewise for a buffer, which must be RAM.
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (table.map Refinement.MemoryMap.Line.entry))
    (hcap : table.length < 65536) (address length : UInt64) :
    Refinement.MemoryMap.ask table address
        (fun l => Core.MemoryMap.buffer address l.base l.size l.use length) =
      Spec.MemoryMap.resolveRam (table.map Refinement.MemoryMap.Line.entry) ⟨address⟩
        length.toNat :=
  Refinement.MemoryMap.buffer_eq_spec o hcap address length
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (table.map Refinement.MemoryMap.Line.entry))
    (hcap : table.length < 65536) {address length : UInt64} {p : Spec.MemoryMap.Place}
    (h : Refinement.MemoryMap.ask table address
      (fun l => Core.MemoryMap.buffer address l.base l.size l.use length) = .ok p) :
    ∃ l, table[p.index]? = some l ∧ Refinement.MemoryMap.useOf l.use = .ram ∧
      l.base.toNat + p.offset = address.toNat ∧ p.offset + length.toNat ≤ l.size.toNat :=
  Refinement.MemoryMap.buffer_in_bounds o hcap h

-- A timer's line is up at its deadline and at no tick before it.
example {t : Spec.Timer.Timer} {now : UInt64} {d : Nat} (h : t.delay now = some d) :
    t.line (now + UInt64.ofNat d) = true ∧ ∀ k < d, t.line (now + UInt64.ofNat k) = false :=
  Spec.Timer.delay_correct h

-- With no deadline it is never up.
example {t : Spec.Timer.Timer} {now : UInt64} (h : t.delay now = none) (count : UInt64) :
    t.line count = false := Spec.Timer.delay_none h count

-- `CPU_ON` starts exactly a processor that is off, at an allowed entry point.
example {m : Spec.MemoryMap.Map} {s : Spec.Power.State} {target entry context : UInt64} :
    (Spec.Power.cpuOn m s target entry context).2 = .start target.toNat entry context ↔
      s[target.toNat]? = some .off ∧ Spec.Power.entryOk m entry = true :=
  Spec.Power.cpuOn_starts_iff

-- A power call changes no processor but its caller and the one it starts.
example {m : Spec.MemoryMap.Map} {s : Spec.Power.State} {caller : Nat} {c : Spec.Power.Call}
    {i : Nat} (hc : i ≠ caller) (hs : ∀ e x, (Spec.Power.step m s caller c).2 ≠ .start i e x)
    (ho : (Spec.Power.step m s caller c).2 ≠ .shutdown)
    (hr : (Spec.Power.step m s caller c).2 ≠ .reset) :
    (Spec.Power.step m s caller c).1[i]? = s[i]? := Spec.Power.step_frame hc hs ho hr

-- A reserved distributor access reads zero and writes nothing.
example {offset : Nat} {width : Spec.Decode.Width}
    (h : Spec.Distributor.Register.ofAccess? offset width = none) (s : Spec.Distributor.Distributor)
    (cpu value : Nat) : s.read cpu offset width = 0 ∧ s.write cpu offset width value = s :=
  ⟨Spec.Distributor.read_reserved h s cpu, Spec.Distributor.write_reserved h s cpu value⟩

-- No write a guest makes breaks the distributor's state.
example {s : Spec.Distributor.Distributor} (wf : s.WellFormed) (cpu offset : Nat)
    (width : Spec.Decode.Width) (value : Nat) : (s.write cpu offset width value).WellFormed :=
  Spec.Distributor.write_wellFormed wf cpu offset width value

-- A processor's writes leave another's private interrupts alone, SGIs aside.
example (s : Spec.Distributor.Distributor) (cpu value : Nat) (r : Spec.Distributor.Register)
    {c n : Nat} (hr : r ≠ .generate) (hc : c ≠ cpu) (hn : n < 32) :
    (s.writeRegister cpu value r).get c n = s.get c n :=
  Spec.Distributor.writeRegister_private s cpu value r hr hc hn

-- An SGI that names a processor is pending there once it has received it, whatever the
-- processor acknowledged after it was sent.
example (s : Spec.Distributor.Distributor) {cpu n targets c : Nat} (hn : n < 16)
    (ht : targets.testBit c = true) (hs : cpu < s.processors) (hl : n < s.lines)
    (n' source : Nat) :
    ((((s.send cpu n targets).acknowledged c n' source).received c).get c n).sources.testBit cpu =
      true :=
  Spec.Distributor.send_received s hn ht hs hl n' source

-- After any run of writes and events, the linked core's distributor is the
-- specification's, and every read answers alike.
example {processors blocks : Nat} (hp : 1 ≤ processors ∧ processors ≤ 8)
    (hb : 1 ≤ blocks ∧ blocks ≤ 32) (events : List (Nat × Refinement.Distributor.Event))
    (he : ∀ e ∈ events, Refinement.Distributor.Possible processors e) :
    let m := events.foldl (fun m e => m.step e.1 e.2)
      (Refinement.Distributor.Banks.reset processors blocks)
    let s := events.foldl (fun s e => Refinement.Distributor.specStep s e.1 e.2)
      (.reset processors (32 * blocks))
    m.distributor = s ∧ ∀ cpu < processors, ∀ offset, ∀ bytes ∈ ([1, 2, 4, 8] : List UInt64),
      (m.readAt cpu offset bytes).toNat =
        s.read cpu offset.toNat (Refinement.Distributor.widthOf bytes) :=
  Refinement.Distributor.distributor_eq_spec hp hb events he

-- The interrupt offered next is the most urgent one that is enabled and pending.
example {s : Spec.Distributor.Distributor} {cpu : Nat} {held : List Spec.Delivery.Held} {n : Nat}
    (h : Spec.Delivery.select s cpu held = some n) :
    n < s.lines ∧ (s.get cpu n).enabled = true ∧ (s.get cpu n).pending n = true ∧
      (∀ x ∈ held, x.number ≠ n) ∧
      ∀ m < s.lines, Spec.Delivery.eligible s cpu held m = true →
        (s.get cpu n).priority < (s.get cpu m).priority ∨
          ((s.get cpu n).priority = (s.get cpu m).priority ∧ n ≤ m) :=
  Spec.Delivery.selected_is_highest_pending_enabled h

-- None is offered only when none may be.
example {s : Spec.Distributor.Distributor} {cpu : Nat} {held : List Spec.Delivery.Held}
    (h : Spec.Delivery.select s cpu held = none) {n : Nat} (hn : n < s.lines) :
    Spec.Delivery.eligible s cpu held n = false := Spec.Delivery.select_none h hn

-- A shared interrupt goes to at most one processor.
example {s : Spec.Distributor.Distributor} {c d n : Nat} (hn : 32 ≤ n)
    (hc : Spec.Delivery.forwards s c n = true) (hd : Spec.Delivery.forwards s d n = true) :
    c = d := Spec.Delivery.shared_goes_to_one hn hc hd

-- After any run, the linked core offers and withdraws what the specification does.
example {processors blocks : Nat} (hp : 1 ≤ processors ∧ processors ≤ 8)
    (hb : 1 ≤ blocks ∧ blocks ≤ 32) (events : List (Nat × Refinement.Distributor.Event))
    (he : ∀ e ∈ events, Refinement.Distributor.Possible processors e) {cpu : Nat}
    (hc : cpu < processors) (held : List Spec.Delivery.Held) :
    let m := events.foldl (fun m e => m.step e.1 e.2)
      (Refinement.Distributor.Banks.reset processors blocks)
    let s := events.foldl (fun s e => Refinement.Distributor.specStep s e.1 e.2)
      (.reset processors (32 * blocks))
    m.offerNext cpu held = (Spec.Delivery.select s cpu held).map (Spec.Delivery.offer s cpu) ∧
      ∀ h : Spec.Delivery.Held, h.source < 2 ^ 64 ∧ h.priority < 2 ^ 64 →
        m.staleAt cpu h = Spec.Delivery.stale s cpu h :=
  Refinement.Distributor.delivery_eq_spec hp hb events he hc held

-- A level interrupt whose line drops before it is acknowledged is withdrawn.
example {s : Spec.Distributor.Distributor} {cpu : Nat} {h : Spec.Delivery.Held}
    (hp : h.progress = .pending) (hs : Spec.Distributor.isSgi h.number = false)
    (hn : h.number < s.lines) (hl : (s.get cpu h.number).latch = false)
    (he : (s.get cpu h.number).edge = false) :
    Spec.Delivery.stale (s.setLine cpu h.number false) cpu h = true :=
  Spec.Delivery.lowered_is_withdrawn hp hs hn hl he

-- After any run of writes, the linked timer's line is up at its deadline and at no tick
-- before, and is never up if it has none.
example (offset : UInt64) (writes : List Refinement.Timer.Write) (now : UInt64) :
    let w := Refinement.Timer.Words.run offset writes
    (∀ d, w.delay now offset = some d → w.line (now + d) offset = true ∧
      ∀ k < d, w.line (now + k) offset = false) ∧
    (w.delay now offset = none → ∀ system, w.line system offset = false) :=
  Refinement.Timer.deadline_correct offset writes now

-- At most one rule covers a system register encoding.
example {e : Spec.SystemRegister.Encoding} {i j : Nat} (hi : i < Spec.SystemRegister.rules.length)
    (hj : j < Spec.SystemRegister.rules.length)
    (ci : Spec.SystemRegister.rules[i].covers e = true)
    (cj : Spec.SystemRegister.rules[j].covers e = true) : i = j :=
  Spec.SystemRegister.rule_unique hi hj ci cj

-- A hidden feature reads as absent, whatever the hardware has.
example : ∀ f ∈ Spec.SystemRegister.hidden, ∀ hardware,
    Spec.SystemRegister.view f.2.1 hardware / 2 ^ (4 * f.2.2) % 2 ^ 4 = 0 :=
  Spec.SystemRegister.hidden_absent

-- The core that answers trapped registers answers as the specification does.
example (esr : UInt64) :
    let answer := (Core.SystemRegister.classify esr).toNat
    let access := Spec.SystemRegister.Access.ofSyndrome esr
    answer % 32 = access.register ∧ answer.testBit 5 = access.read ∧
    Refinement.SystemRegister.classOf (answer / 256 % 8) =
      Spec.SystemRegister.classify access.encoding access.read ∧
    answer / 65536 = access.encoding.crm * 8 + access.encoding.op2 :=
  Refinement.SystemRegister.classify_eq_spec esr
example (register hardware : UInt64) : (Core.SystemRegister.view register hardware).toNat =
    Spec.SystemRegister.view (register.toNat / 8, register.toNat % 8) hardware.toNat :=
  Refinement.SystemRegister.view_eq_spec register hardware

-- The core that starts and stops processors is the specification's machine.
example (m : Spec.MemoryMap.Map) {states count : UInt64} (hc : count.toNat ≤ 32)
    (caller : UInt64) (c : Spec.Power.Call) :
    let answer := Core.Power.outcome c.x0 c.x1 c.x2 states count
      (if (Spec.MemoryMap.resolveRam m ⟨c.argument c.x2⟩ 4).toOption.isSome then 1 else 0)
    (Refinement.Power.statesOf (Core.Power.next answer states count caller
        (Core.Power.argument c.x0 c.x1)) count,
      Refinement.Power.outcomeOf answer (c.argument c.x1) (c.argument c.x2) (c.argument c.x3)) =
    Spec.Power.step m (Refinement.Power.statesOf states count) caller.toNat c :=
  Refinement.Power.step_eq_spec m hc caller c
example (c : Spec.Power.Call) : Core.Power.starts c.x0 = 1 ↔
    Spec.Power.Function.ofId? c.id = some .cpuOn := Refinement.Power.starts_eq_spec c
example {states count : UInt64} (hc : count.toNat ≤ 32) (i : UInt64) :
    Refinement.Power.statesOf (Core.Power.resumed states count i 3) count =
      Spec.Power.arrived (Refinement.Power.statesOf states count) i.toNat :=
  Refinement.Power.arrived_eq_spec hc i
example {states count : UInt64} (hc : count.toNat ≤ 32) (i : UInt64) :
    Refinement.Power.statesOf (Core.Power.resumed states count i 2) count =
      Spec.Power.woken (Refinement.Power.statesOf states count) i.toNat :=
  Refinement.Power.woken_eq_spec hc i

-- A guest's images lie in its RAM, apart, where the boot protocol wants them.
example {ram : Region} {h : Spec.KernelImage.Header} {file initramfs tree : Nat}
    {l : Spec.KernelImage.Layout} (hbase : ram.base.toNat % 4096 = 0)
    (hp : Spec.KernelImage.place ram h file initramfs tree = .ok l) :
    l.kernel + max h.imageSize file ≤ l.initramfs ∧ l.initramfs + initramfs ≤ l.tree ∧
      l.tree + tree ≤ ram.size.toNat ∧ (ram.base.toNat + l.kernel) % 4 = 0 ∧
      (∃ start, start % 2 ^ 21 = 0 ∧ ram.base.toNat ≤ start ∧
        ram.base.toNat + l.kernel = start + h.textOffset) ∧
      ram.base.toNat + l.initramfs + initramfs ≤
        (ram.base.toNat + l.kernel) / 2 ^ 30 * 2 ^ 30 + 2 ^ 35 ∧
      (ram.base.toNat + l.tree) % 8 = 0 ∧ tree ≤ 2 ^ 21 :=
  have g := Spec.KernelImage.place_good hbase hp
  ⟨g.kernel_first, g.tree_last, g.in_ram, g.entry_aligned, g.kernel_aligned, g.in_window,
    g.tree_aligned⟩
example {ram : Region} (hbase : ram.base.toNat % 4096 = 0) (hsize : ram.size.toNat % 4096 = 0)
    (hend : ram.base.toNat + ram.size.toNat < 2 ^ 64)
    (word1 word2 word7 file initramfs tree : UInt64) :
    match Spec.KernelImage.place ram (.ofWords word1 word2 word7) file.toNat initramfs.toNat
        tree.toNat with
    | .ok l => ∃ w, Refinement.KernelImage.layout ram word1 word2 word7 file initramfs tree =
        .ok w ∧ (⟨w.1.toNat, w.2.1.toNat, w.2.2.toNat⟩ : Spec.KernelImage.Layout) = l
    | .error e => ∃ w, Refinement.KernelImage.layout ram word1 word2 word7 file initramfs tree =
        .error w ∧ w.toNat = Refinement.KernelImage.refusalWord e :=
  Refinement.KernelImage.layout_eq_spec hbase hsize hend word1 word2 word7 file initramfs tree

-- A reader of the flattened format gets back any tree that was written, and what
-- the core emits is the tree the specification gives the guest.
example {rs : List Spec.DeviceTree.Reservation} {names : List (List UInt8)}
    {n : Spec.DeviceTree.Node} (h : n.Valid rs names) :
    Spec.DeviceTree.read (Spec.DeviceTree.write rs names n) = some (rs, n) := Spec.DeviceTree.read_write h
example {g : Spec.Board.Guest} (h : g.Valid) :
    Refinement.DeviceTree.words g = Spec.DeviceTree.write (Spec.Board.reservations g)
      Spec.Board.names (Spec.Board.tree g) :=
  Refinement.DeviceTree.words_eq h
example {g : Spec.Board.Guest} (h : g.Valid) :
    Spec.DeviceTree.read (Refinement.DeviceTree.words g) =
      some (Spec.Board.reservations g, Spec.Board.tree g) :=
  Refinement.DeviceTree.read_words h
example {g : Spec.Board.Guest} (h : g.Valid) :
    (Refinement.DeviceTree.lengthOf g).toNat =
      4 * (Spec.DeviceTree.write (Spec.Board.reservations g) Spec.Board.names
        (Spec.Board.tree g)).length ∧
      (Refinement.DeviceTree.lengthOf g).toNat ≤ 6636 := Refinement.DeviceTree.length_eq h
example {g : Spec.Board.Guest} (hp : g.processors < 2 ^ 64)
    (hc : g.commandLine.length < 2 ^ 64) :
    g.Valid ↔ Refinement.DeviceTree.lengthOf g ≠ 0 ∧
      Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd (Refinement.DeviceTree.has g)
        g.window g.common = 1 ∧
      (0 : UInt8) ∉ g.commandLine := Refinement.DeviceTree.valid_iff hp hc

-- The core that hands a guest an exception does what the processor would.
example (status table : UInt64) : (Core.Exception.vector status table).toNat =
    Spec.Exception.vector status table := Refinement.Exception.vector_eq_spec status table
example (old control : UInt64) : (Core.Exception.status old control).toNat =
    Spec.Exception.status old control := Refinement.Exception.status_eq_spec old control
example (reason : Spec.Exception.Reason) (esr status : UInt64) :
    (Core.Exception.syndrome (Refinement.Exception.reasonWord reason) esr status).toNat =
      (Spec.Exception.syndrome reason esr (.ofStatus status)).value +
        if Spec.Exception.reportsAddress reason esr then 2 ^ 32 else 0 :=
  Refinement.Exception.syndrome_eq_spec reason esr status

-- A guest's handler starts at EL1 with everything masked, in its own vector table.
example (old control : UInt64) {i : Nat} (hi : i < 10) :
    Spec.Exception.status old control / 2 ^ (1 * i) % 2 ^ 1 = 0x3c5 / 2 ^ (1 * i) % 2 ^ 1 :=
  Spec.Exception.status_masked old control hi
example (status table : UInt64) :
    table.toNat / 2 ^ 11 * 2 ^ 11 ≤ Spec.Exception.vector status table ∧
      Spec.Exception.vector status table < table.toNat / 2 ^ 11 * 2 ^ 11 + 2 ^ 11 :=
  Spec.Exception.vector_in_table status table

-- No write takes a virtio device's status a step out of order.
example (d : Spec.VirtioTransport.Device) (s : Spec.VirtioTransport.State) (value : Nat) :
    (Spec.VirtioTransport.writeStatus d s value).1.phase = .reset ∨
      (Spec.VirtioTransport.writeStatus d s value).1.phase = s.phase ∨
      s.phase.next = some (Spec.VirtioTransport.writeStatus d s value).1.phase :=
  Spec.VirtioTransport.writeStatus_in_order d s value

-- No write breaks the transport's state, and a device hears only of a live queue.
example {m : Spec.MemoryMap.Map} {d : Spec.VirtioTransport.Device} {s : Spec.VirtioTransport.State}
    (wf : Spec.VirtioTransport.WellFormed m d s) (offset : Nat) (width : Spec.Decode.Width)
    (value : Nat) :
    Spec.VirtioTransport.WellFormed m d (Spec.VirtioTransport.write m d s offset width value).1 :=
  Spec.VirtioTransport.write_wellFormed wf offset width value
example {m : Spec.MemoryMap.Map} {d : Spec.VirtioTransport.Device} {s : Spec.VirtioTransport.State}
    {offset : Nat} {width : Spec.Decode.Width} {value i : Nat}
    (h : (Spec.VirtioTransport.write m d s offset width value).2 = .notify i) :
    s.phase = .live ∧ ∃ q, s.queues[i]? = some q ∧ q.ready = true :=
  Spec.VirtioTransport.notify_only_live h

-- After any run, the linked transport is the specification's, and a queue it calls
-- enabled is one the device can use.
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (Refinement.MemoryMap.mapOf table)) (hcap : table.length < 65536)
    (f : Refinement.VirtioTransport.Fixed) (events : List Refinement.VirtioTransport.Event) :
    let w := (Refinement.VirtioTransport.Words.new f).run table f events
    let s := Refinement.VirtioTransport.specRun table f (.reset f.device 0) events
    w.2 = s.2 ∧ (∀ offset width, (w.1.read f offset width).toNat =
        Spec.VirtioTransport.read f.device s.1 offset.toNat width) ∧
      w.1.line = s.1.line ∧ w.1 = Refinement.VirtioTransport.wordsOf s.1 :=
  Refinement.VirtioTransport.transport_eq_spec o hcap f events
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (Refinement.MemoryMap.mapOf table)) (hcap : table.length < 65536)
    (f : Refinement.VirtioTransport.Fixed) (events : List Refinement.VirtioTransport.Event)
    {i : Nat} {w : Refinement.VirtioTransport.Slot}
    (hw : ((Refinement.VirtioTransport.Words.new f).run table f events).1.queues[i]? = some w)
    (hr : 0x100000000 ≤ w.shape) :
    ∃ q limit, w = Refinement.VirtioTransport.slotOf q ∧ f.limits[i]? = some limit ∧
      q.valid (Refinement.MemoryMap.mapOf table) limit.toNat = true :=
  Refinement.VirtioTransport.enabled_is_valid o hcap f events hw hr

-- A confined device's driver agrees to keep to what the device can reach, and the queues
-- that the linked core then calls enabled lie in the device's pool.
example {m : Spec.MemoryMap.Map} {d : Spec.VirtioTransport.Device} {s : Spec.VirtioTransport.State}
    (wf : Spec.VirtioTransport.WellFormed m d.confined s)
    (h : s.phase.pastAgreement = true) : s.taken.testBit 33 = true :=
  Spec.VirtioTransport.confined_agrees wf h
example (f : Refinement.VirtioTransport.Fixed) : f.confined.device = f.device.confined :=
  Refinement.VirtioTransport.confined_device f
example {pool : Spec.GuestMem.Region} (hp : pool.endAddr < 2 ^ 64)
    (hs : pool.size.toNat % pageSize = 0) (f : Refinement.VirtioTransport.Fixed)
    (events : List Refinement.VirtioTransport.Event) {i : Nat}
    {w : Refinement.VirtioTransport.Slot}
    (hw : ((Refinement.VirtioTransport.Words.new f.confined).run
      (Refinement.VirtioTransport.poolTable pool.base.val pool.size) f.confined
      events).1.queues[i]? = some w)
    (hr : 0x100000000 ≤ w.shape) :
    ∃ q, w = Refinement.VirtioTransport.slotOf q ∧ ∀ a ∈ q.areas, a.1 % a.2.1 = 0 ∧
      pool.base.toNat ≤ a.1 ∧ a.1 + a.2.2 ≤ pool.endAddr :=
  Refinement.VirtioTransport.confined_in_pool hp hs f events hw hr

-- Once the linked core reads the status register as 0, the device holds no queue; and none
-- that reads as off, unless a reset waits.
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (Refinement.MemoryMap.mapOf table)) (hcap : table.length < 65536)
    (f : Refinement.VirtioTransport.Fixed) (events : List Refinement.VirtioTransport.Event)
    (hz : ((Refinement.VirtioTransport.Words.new f).run table f events).1.read f 0x70 .word = 0)
    (i : Nat) :
    Refinement.VirtioTransport.heldRun table f (.reset f.device 0) (fun _ => false) events i =
      false :=
  Refinement.VirtioTransport.zero_after_run o hcap f events hz i
example {s : Spec.VirtioTransport.State} {held : Spec.VirtioTransport.Held}
    (h : Spec.VirtioTransport.Shows s held) (hr : s.releasing = false) {i : Nat}
    {q : Spec.VirtioTransport.Queue} (hq : s.queues[i]? = some q) (hoff : q.ready = false) :
    held i = false :=
  Spec.VirtioTransport.off_is_let_go h hr hq hoff

-- The linked walk of a virtqueue is the specification's whatever each read returned, reads
-- no more descriptors than the queue has, and so takes only sound chains.
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (Refinement.MemoryMap.mapOf table)) (hcap : table.length < 65536)
    {count : Nat} {size : UInt64} (hs : size.toNat ≤ 64 * count)
    (words : Refinement.Virtqueue.Words) (head : UInt64) :
    (Refinement.Virtqueue.walk table count size words head).1 =
      Spec.Virtqueue.walk (Refinement.MemoryMap.mapOf table) size.toNat
        (Refinement.Virtqueue.readsOf words) head.toNat :=
  Refinement.Virtqueue.walk_eq_spec o hcap hs words head
example (table : List Refinement.MemoryMap.Line) {count : Nat} {size : UInt64}
    (hs : size.toNat ≤ 64 * count) (words : Refinement.Virtqueue.Words) (head : UInt64) :
    (Refinement.Virtqueue.walk table count size words head).2 ≤ size.toNat :=
  (Refinement.Virtqueue.walk_bounded table hs words head).1
example {table : List Refinement.MemoryMap.Line}
    (o : Spec.MemoryMap.Ordered (Refinement.MemoryMap.mapOf table)) (hcap : table.length < 65536)
    {count : Nat} {p : Spec.Virtqueue.Position} (hs : p.size < 2 ^ 16) (hc : p.size ≤ 64 * count)
    (published : UInt16) (heads : Nat → UInt16) (words : Refinement.Virtqueue.Words) :
    (Refinement.Virtqueue.deviceOf p).take table count published heads words =
      (Spec.Virtqueue.take (Refinement.MemoryMap.mapOf table) p published heads
        (Refinement.Virtqueue.readsOf words)).map
          fun (chain, p) => (chain, Refinement.Virtqueue.deviceOf p) :=
  Refinement.Virtqueue.take_eq_spec o hcap hs hc published heads words

-- The linked core interrupts a driver as the specification says: exactly when the chain it
-- named is among those given back.  A device that sleeps is told of the next one.
example (p : Spec.Virtqueue.Position) (named : Bool) (asked : UInt16) :
    (Refinement.Virtqueue.deviceOf p).signal named asked =
      let (told, p) := Spec.Virtqueue.signal p (if named then .index asked else .flags asked)
      (told, Refinement.Virtqueue.deviceOf p) :=
  Refinement.Virtqueue.signal_eq_spec p named asked
example (p : Spec.Virtqueue.Position) (event : UInt16) :
    (Spec.Virtqueue.signal p (.index event)).1 = true ↔
      ∃ k < p.owed, p.returned - .ofNat p.owed + .ofNat k = event :=
  Spec.Virtqueue.signal_iff p event
example (p : Spec.Virtqueue.Position) {old : UInt16} {before more : Nat}
    (hold : old + .ofNat before = p.taken) (hmore : 0 < more) (h : before + more < 2 ^ 16) :
    Spec.Virtqueue.crosses (Spec.Virtqueue.listen p) old (p.taken + .ofNat more) = true :=
  Spec.Virtqueue.listen_hears p hold hmore h

-- An accepted descriptor chain is in bounds, acyclic and no longer than the
-- queue, whatever each read of guest memory returned.
example {m : Spec.MemoryMap.Map} (wf : Spec.MemoryMap.WellFormed m) {size : Nat}
    {reads : Nat → Nat → Spec.Virtqueue.Descriptor} {head : Nat}
    {chain : List Spec.Virtqueue.Buffer} (h : Spec.Virtqueue.walk m size reads head = .ok chain) :
    chain.length ≤ size ∧ (chain.map (·.entry)).Nodup ∧ (∀ b ∈ chain, b.entry < size) ∧
      (∀ b ∈ chain, ∃ e, m[b.place.index]? = some e ∧ e.use = .ram ∧
        b.place.offset + b.length ≤ e.region.size.toNat) ∧
      chain.Pairwise (fun earlier later => earlier.writable = true → later.writable = true) ∧
      Spec.Virtqueue.total chain.reverse ≤ 2 ^ 32 := Spec.Virtqueue.walk_sound wf h

-- Every block request header that is long enough parses.
example (bytes : List UInt8) :
    (∃ r, Spec.VirtioDevice.parseBlock bytes = .ok r) ↔ 16 ≤ bytes.length :=
  Spec.VirtioDevice.parseBlock_total bytes

-- An allowed block transfer stays inside the device.
example {capacity sector length : Nat}
    (h : Spec.VirtioDevice.transferOk capacity sector length = true) :
    512 * sector + length ≤ 512 * capacity := Spec.VirtioDevice.transfer_in_capacity h

-- Every sector that a block request reads or writes is one that the device has.
example {capacity readable writable : Nat} {bytes : List UInt8} {sector length : Nat}
    (h : Spec.VirtioDevice.blockAction capacity bytes readable writable = .read sector length ∨
      Spec.VirtioDevice.blockAction capacity bytes readable writable = .write sector length) :
    512 * sector + length ≤ 512 * capacity := Spec.VirtioDevice.action_in_capacity h

-- No block request moves more than 62 buffers of 64 KiB, however often it names the same memory.
example {capacity readable writable : Nat} {bytes : List UInt8} {sector length : Nat}
    (h : Spec.VirtioDevice.blockAction capacity bytes readable writable = .read sector length ∨
      Spec.VirtioDevice.blockAction capacity bytes readable writable = .write sector length) :
    length ≤ 62 * 65536 := Spec.VirtioDevice.action_limited h

-- The linked core answers a block request as the specification does.
example (capacity kind sector readable writable : UInt64) (bytes : List UInt8)
    (length : bytes.length = min 16 readable.toNat)
    (first : kind.toNat = Spec.VirtioDevice.number bytes 0 8)
    (second : sector.toNat = Spec.VirtioDevice.number bytes 8 8) :
    Refinement.VirtioDevice.action sector.toNat readable.toNat writable.toNat
      (Core.VirtioDevice.block capacity kind sector readable writable) =
      Spec.VirtioDevice.blockAction capacity.toNat bytes readable.toNat writable.toNat :=
  Refinement.VirtioDevice.block_eq_spec capacity kind sector readable writable bytes length first
    second

-- The linked core answers an aligned read of a device's configuration as the specification does.
example (words : List UInt64) (offset : UInt64) (width : Spec.Decode.Width)
    (aligned : offset.toNat % width.bytes = 0) :
    (Core.VirtioDevice.configuration offset (.ofNat width.bytes)
      (words[offset.toNat / 8]?.getD 0)).toNat =
      Spec.VirtioDevice.readConfiguration (Refinement.VirtioDevice.space words) offset.toNat width :=
  Refinement.VirtioDevice.configuration_eq_spec words offset width aligned

-- The words that the monitor gives a screen's driver are the configuration that is specified.
example : Refinement.VirtioDevice.space Refinement.VirtioDevice.screenWords =
    Spec.VirtioGpu.configuration false := Refinement.VirtioDevice.space_screenWords

-- What a guest sends is a frame of a frame's size that its buffers hold, or it does not leave.
example {bytes : List UInt8} {readable writable length : Nat}
    (h : Spec.VirtioDevice.networkAction bytes readable writable = .send length) :
    12 + length = readable ∧ 14 ≤ length ∧ length ≤ 1518 := Spec.VirtioDevice.sent_in_buffers h
-- The linked code reads a packet's header, and says whether a frame fits, as the specification
-- does; and a network device's configuration is the specification's.
example (header readable writable : UInt64) (bytes : List UInt8)
    (length : bytes.length = min 12 readable.toNat)
    (first : header.toNat = Spec.VirtioDevice.number bytes 0 8) :
    Refinement.VirtioDevice.networkAnswer
        (Core.VirtioDevice.networkSend header readable writable) =
      Spec.VirtioDevice.networkAction bytes readable.toNat writable.toNat :=
  Refinement.VirtioDevice.network_eq_spec header readable writable bytes length first
example (writable length : UInt64) :
    Core.VirtioDevice.networkFits writable length =
      if Spec.VirtioDevice.networkFits writable.toNat length.toNat then 1 else 0 :=
  Refinement.VirtioDevice.networkFits_eq_spec writable length
example (address : UInt64) (mtu : UInt16) (h : address.toNat < 2 ^ 48) :
    Refinement.VirtioDevice.space (Refinement.VirtioDevice.networkWords address mtu) =
      Spec.VirtioDevice.networkConfiguration (Spec.VirtioDevice.encode 6 address.toNat) true
        mtu.toNat ++ Spec.VirtioDevice.encode 4 0 :=
  Refinement.VirtioDevice.space_networkWords address mtu h

-- A console's configuration is the specification's.
example (columns rows : UInt16) :
    Refinement.VirtioDevice.space (Refinement.VirtioDevice.consoleWords columns rows) =
      Spec.VirtioDevice.consoleConfiguration columns.toNat rows.toNat ++
        Spec.VirtioDevice.encode 4 0 :=
  Refinement.VirtioDevice.space_consoleWords columns rows
-- So is that of a guest's sockets.
example (guest : UInt64) :
    Refinement.VirtioDevice.space (Refinement.VirtioDevice.socketWords guest) =
      Spec.VirtioDevice.socketConfiguration guest.toNat ++ Spec.VirtioDevice.encode 8 0 :=
  Refinement.VirtioDevice.space_socketWords guest

-- A guest's clock answers as its specification does, and once set it goes on from there.
example (offset now ahead : UInt64) : (Core.Clock.read offset now ahead).toNat =
    Spec.Clock.read offset.toNat now.toNat ahead.toNat :=
  Refinement.Clock.read_eq_spec offset now ahead
example (offset value now ahead : UInt64) : (Core.Clock.write offset value now ahead).toNat =
    Spec.Clock.write offset.toNat value.toNat now.toNat ahead.toNat :=
  Refinement.Clock.write_eq_spec offset value now ahead
example (value now ahead passed : Nat) :
    Spec.Clock.read 0 (now + passed) (Spec.Clock.write 8 value now ahead) =
      (value + passed) % 2 ^ 32 := Spec.Clock.read_after_set value now ahead passed

-- What a guest takes between two counts costs no more than the ticks between them and a burst.
example (r : Spec.Allowance.Rate) {last : Nat} (requests : List (Nat × Nat)) (first whole : Nat)
    (h : whole ≤ first + r.burst) (ordered : Spec.Allowance.Ordered first last requests) :
    (r.run whole requests).1 * r.cost + max first whole ≤ last + r.burst :=
  Spec.Allowance.run_bounded r requests first whole h ordered
-- One that waits as long as it is told has something then, and not before.
example {r : Spec.Allowance.Rate} (h : 0 < r.cost ∧ r.cost ≤ r.burst) (now whole ticks : Nat) :
    0 < r.left (now + ticks) whole ↔ r.delay now whole ≤ ticks :=
  Spec.Allowance.delay_correct h now whole ticks
-- The linked code gives what the specification does, and keeps what the next call needs.
example {now whole cost burst : UInt64} (wanted : UInt64)
    (hn : now.toNat + burst.toNat < 2 ^ 64) (hw : whole.toNat ≤ now.toNat + burst.toNat) :
    let r : Spec.Allowance.Rate := ⟨cost.toNat, burst.toNat⟩
    let granted := Core.Allowance.grant now whole wanted cost burst
    let next := Core.Allowance.after now whole granted cost
    granted.toNat = r.grant now.toNat whole.toNat wanted.toNat ∧
      next.toNat = r.after now.toNat whole.toNat (r.grant now.toNat whole.toNat wanted.toNat) ∧
      next.toNat ≤ now.toNat + burst.toNat := Refinement.Allowance.take_eq_spec wanted hn hw
example {now whole cost burst : UInt64} (hn : now.toNat + burst.toNat + cost.toNat < 2 ^ 64)
    (hw : whole.toNat ≤ now.toNat + burst.toNat) :
    (Core.Allowance.delay now whole cost burst).toNat =
      Spec.Allowance.Rate.delay ⟨cost.toNat, burst.toNat⟩ now.toNat whole.toNat :=
  Refinement.Allowance.delay_eq_spec hn hw

-- A guest that is held or let go on does not see its count move, whatever happens to it.
example {restarted : Bool} {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State} {now : Nat}
    (h : s.Fits r now) (e : Spec.Lifecycle.Event)
    (h1 : s.phase = .running ∨ s.phase = .paused)
    (h2 : (Spec.Lifecycle.step restarted r s now e).1.phase = .running ∨
      (Spec.Lifecycle.step restarted r s now e).1.phase = .paused) :
    (Spec.Lifecycle.step restarted r s now e).1.count now = s.count now :=
  Spec.Lifecycle.count_step h e h1 h2
-- While it is held its count stands still, and while it runs it goes as the system's does.
example {s : Spec.Lifecycle.State} (h : s.phase = .paused) (now later : Nat) :
    s.count later = s.count now := Spec.Lifecycle.paused_count h now later
example {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State} {now : Nat} (h : s.Fits r now)
    (hp : s.phase = .running) (ticks : Nat) : s.count (now + ticks) = s.count now + ticks :=
  Spec.Lifecycle.running_count h hp ticks
example {restarted : Bool} {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State} {now : Nat}
    (h : s.phase = .starting) :
    let next := (Spec.Lifecycle.step restarted r s now .begun).1
    next.phase = .running ∧ next.count now = 0 := Spec.Lifecycle.begun_count h
-- Only its manager starts a guest that was stopped, or one that ended if its manifest says so.
example {restarted : Bool} {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State} {now : Nat}
    {e : Spec.Lifecycle.Event} (h : s.phase = .stopped) (he : e ≠ .start) :
    Spec.Lifecycle.step restarted r s now e = (s, .none) := Spec.Lifecycle.stopped_stays h he
example {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State} {now : Nat} (h : s.phase = .running)
    (why : Spec.Lifecycle.End) :
    (Spec.Lifecycle.step false r s now (.ended why)).1.phase = .stopped :=
  Spec.Lifecycle.ended_stops h why
-- The starts that nobody asked for cost no more than the ticks between two counts and a burst,
-- and a guest that waits for one gets it.
example {restarted : Bool} {r : Spec.Allowance.Rate} {last : Nat}
    (events : List (Nat × Spec.Lifecycle.Event)) (s : Spec.Lifecycle.State) (first : Nat)
    (h : s.whole ≤ first + r.burst) (ordered : Spec.Lifecycle.InOrder first last events) :
    Spec.Lifecycle.ownStarts restarted r s events * r.cost + max first s.whole ≤ last + r.burst :=
  Spec.Lifecycle.restarts_bounded events s first h ordered
example {restarted : Bool} {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State}
    (hr : 0 < r.cost ∧ r.cost ≤ r.burst) (h : s.phase = .waiting) (now ticks : Nat) :
    (Spec.Lifecycle.step restarted r s (now + ticks) .due).2 = .start ↔ s.delay r now ≤ ticks :=
  Spec.Lifecycle.due_starts hr h now ticks
-- No two starts of a guest have one number.
example {restarted : Bool} {r : Spec.Allowance.Rate} (events : List (Nat × Spec.Lifecycle.Event))
    (s : Spec.Lifecycle.State) :
    (Spec.Lifecycle.run restarted r s events).1.starts =
      s.starts + (Spec.Lifecycle.run restarted r s events).2.count .start :=
  Spec.Lifecycle.starts_run events s
-- The linked code does what the specification says, in every state that can be.
example {restarted : Bool} {cost burst now : UInt64} {w : Refinement.Lifecycle.Words}
    {s : Spec.Lifecycle.State} (hw : w.Hold s) (hr : 0 < cost.toNat ∧ cost.toNat ≤ burst.toNat)
    (hf : s.Fits ⟨cost.toNat, burst.toNat⟩ now.toNat) (hn : now.toNat + burst.toNat < 2 ^ 64)
    (hs : s.starts + 1 < 2 ^ 64) (e : Spec.Lifecycle.Event) :
    let spec := Spec.Lifecycle.step restarted ⟨cost.toNat, burst.toNat⟩ s now.toNat e
    let core := Refinement.Lifecycle.step restarted cost burst w now
      (Refinement.Lifecycle.eventWord e)
    core.1.Hold spec.1 ∧ core.2 = Refinement.Lifecycle.actionWord spec.2 :=
  Refinement.Lifecycle.step_eq_spec hw hr hf hn hs e
example {restarted : Bool} {r : Spec.Allowance.Rate} {s : Spec.Lifecycle.State} {now : Nat}
    (h : s.Fits r now) (e : Spec.Lifecycle.Event) :
    (Spec.Lifecycle.step restarted r s now e).1.Fits r now := Spec.Lifecycle.fits_step h e

-- It does not matter how often somebody looks at a watchdog, and it says for how long nobody need.
example {now later : Nat} (s : Spec.Watchdog.State) (h : now ≤ later) :
    Spec.Watchdog.pass (Spec.Watchdog.pass s now) later = Spec.Watchdog.pass s later :=
  Spec.Watchdog.pass_pass s h
example {s : Spec.Watchdog.State} {now rest : Nat} (h : Spec.Watchdog.quiet s now = some rest)
    (ticks : Nat) :
    Spec.Watchdog.pass s (now + ticks) = Spec.Watchdog.pass s now ↔ ticks ≤ rest :=
  Spec.Watchdog.quiet_correct h ticks
-- A guest that pets its watchdog in time hears nothing of it.  One that does not is warned as soon
-- as its time is over, and hangs after as much time again.
example {s : Spec.Watchdog.State} {now later : Nat} (hl : later ≤ now + s.ticks)
    (hon : s.on = true) : Spec.Watchdog.pass (s.petted now) later = s.petted now :=
  Spec.Watchdog.petted_quiet hl hon
example {s : Spec.Watchdog.State} (now later : Nat) (hon : s.on = true) :
    (Spec.Watchdog.pass (s.petted now) later).warns = decide (now + s.ticks < later) ∧
      (Spec.Watchdog.pass (s.petted now) later).hung =
        decide (now + s.ticks + 1 + s.ticks < later) := Spec.Watchdog.unpetted now later hon
-- One that is off never says anything.
example {s : Spec.Watchdog.State} {now : Nat} (h : s.on = false) : Spec.Watchdog.pass s now = s :=
  Spec.Watchdog.off_pass h
-- The linked code does what the specification says.
example {w : Refinement.Watchdog.Words} {s : Spec.Watchdog.State} {now : UInt64} (hw : w.Hold s)
    (hn : now.toNat < 2 ^ 63) :
    (Refinement.Watchdog.passed w now).Hold (Spec.Watchdog.pass s now.toNat) :=
  Refinement.Watchdog.pass_eq_spec hw hn
example {w : Refinement.Watchdog.Words} {s : Spec.Watchdog.State} {register value now : UInt64}
    (hw : w.Hold s) (hn : now.toNat < 2 ^ 63) :
    (Refinement.Watchdog.written w register value now).Hold
      (Spec.Watchdog.write s register.toNat value.toNat now.toNat) :=
  Refinement.Watchdog.write_eq_spec hw hn
example {w : Refinement.Watchdog.Words} {s : Spec.Watchdog.State} {register now : UInt64}
    (hw : w.Hold s) (hn : now.toNat < 2 ^ 63) :
    (let w := Refinement.Watchdog.passed w now
     Core.Watchdog.read register w.status w.ticks w.last).toNat =
      Spec.Watchdog.read s register.toNat now.toNat := Refinement.Watchdog.read_eq_spec hw hn
example {w : Refinement.Watchdog.Words} {s : Spec.Watchdog.State} {now : UInt64} (hw : w.Hold s)
    (hn : now.toNat < 2 ^ 63) :
    (let w := Refinement.Watchdog.passed w now
     Core.Watchdog.quiet w.status w.last now).toNat =
      (Spec.Watchdog.quiet s now.toNat).getD (2 ^ 64 - 1) := Refinement.Watchdog.quiet_eq_spec hw hn

-- A socket packet carries the address of the guest that sent it.
example {guest : Nat} {bytes : List UInt8} {p : Spec.VirtioDevice.SocketHeader}
    (h : Spec.VirtioDevice.parseSocket guest bytes = .ok p) :
    p.source = guest ∧ p.length < 2 ^ 32 := Spec.VirtioDevice.parseSocket_sound h

-- A screen command that makes sense by itself is read as itself, with any fence.
example {c : Spec.VirtioGpu.Command} {fence : Option Nat}
    (h : (∀ w ∈ c.body, w < 2 ^ 32) ∧ c.check = .ok c) (hf : ∀ n ∈ fence, n < 2 ^ 64) :
    Spec.VirtioGpu.parse c.queue (c.bytes fence) = .ok c := Spec.VirtioGpu.parse_bytes h hf

-- An accepted screen command came by its own queue and makes sense by itself.
example {queue : Spec.VirtioGpu.Queue} {bytes : List UInt8} {c : Spec.VirtioGpu.Command}
    (h : Spec.VirtioGpu.parse queue bytes = .ok c) :
    c.queue = queue ∧ (∀ w ∈ c.body, w < 2 ^ 32) ∧ c.check = .ok c := Spec.VirtioGpu.parse_valid h

-- An answer has the fence of its command.
example (a : Spec.VirtioGpu.Answer) {bytes : List UInt8} :
    Spec.VirtioGpu.fence? (a.bytes (Spec.VirtioGpu.fence? bytes)) = Spec.VirtioGpu.fence? bytes :=
  Spec.VirtioGpu.answer_fence a

-- A refused screen command is answered with one of the standard's errors.
example (why : Spec.VirtioGpu.Refusal) : 0x1200 ≤ why.code ∧ why.code ≤ 0x1205 :=
  Spec.VirtioGpu.refusal_is_an_error why

-- Every event that a keyboard or a pointer may say is read back as itself.
example {kind : Spec.VirtioInput.Kind} {e : Spec.VirtioInput.Event} (h : kind.says e = true) :
    Spec.VirtioInput.parse kind e.bytes = .ok e := Spec.VirtioInput.parse_bytes h

-- An accepted event is one the device may say, and has the numbers that were sent.
example {kind : Spec.VirtioInput.Kind} {bytes : List UInt8} {e : Spec.VirtioInput.Event}
    (h : Spec.VirtioInput.parse kind bytes = .ok e) :
    kind.says e = true ∧ bytes.length = 8 ∧ e.type = Spec.VirtioDevice.number bytes 0 2 ∧
      e.code = Spec.VirtioDevice.number bytes 2 2 ∧ e.value = Spec.VirtioDevice.number bytes 4 4 :=
  Spec.VirtioInput.parse_sound h

-- A device says only what it told its driver that it has.
example {kind : Spec.VirtioInput.Kind} {e : Spec.VirtioInput.Event} (h : kind.says e = true)
    (hr : e ≠ .report) : Spec.VirtioInput.isSet (kind.answer 0x11 e.type) e.code = true :=
  Spec.VirtioInput.said_is_announced h hr

-- The linked core gives the keyboard's and the pointer's configuration for whatever the driver asks.
example (k : Spec.VirtioInput.Kind) (q : Spec.VirtioInput.Question) (hs : q.select < 256)
    (hd : q.detail < 256) :
    Refinement.VirtioDevice.space ((List.range 17).map fun n => Core.VirtioInput.configuration
      (Refinement.VirtioInput.device k) (Refinement.VirtioInput.packed q) (.ofNat n)) =
      Spec.VirtioInput.configuration k q := Refinement.VirtioInput.space_words k q hs hd

-- It takes the question as it is specified.
example (q : Spec.VirtioInput.Question) (hs : q.select < 256) (hd : q.detail < 256)
    (offset size value : UInt64) :
    Core.VirtioInput.question (Refinement.VirtioInput.packed q) offset size value =
      Refinement.VirtioInput.packed (q.write offset.toNat size.toNat value.toNat) :=
  Refinement.VirtioInput.question_correct q hs hd offset size value

-- It writes an event as it is specified, and none that the device may not say.
example (k : Spec.VirtioInput.Kind) (e : Spec.VirtioInput.Event)
    (h : Refinement.VirtioInput.Small e) :
    (Core.VirtioInput.event (Refinement.VirtioInput.device k) (.ofNat e.type) (.ofNat e.code)
      (.ofNat e.value)).toNat =
      if k.says e then Spec.VirtioDevice.number e.bytes 0 8 else 2 ^ 64 - 1 :=
  Refinement.VirtioInput.event_correct k e h

-- The linked file header core answers as the specification does.
example (h : Spec.Elf.Header) (length : UInt64) :
    (let w := Core.Elf.segments h.identity h.padding h.machine h.table h.sizes h.counts length
     if w = 0 then none else some w.toNat) = Spec.Elf.segments? h length :=
  Refinement.Elf.segments_eq_spec h length

-- The loop over the linked segment core accepts what the specification does.
example (length lowest : UInt64) (hs : List Spec.Elf.ProgramHeader) :
    Refinement.Elf.scan length lowest hs =
      (Spec.Elf.scan length.toNat lowest.toNat hs).isSome :=
  Refinement.Elf.scan_eq_spec length lowest hs

-- Every segment of an accepted program file is inside the file and the user
-- address space, and no address is on a page of two of them.
example {length lowest : Nat} {hs : List Spec.Elf.ProgramHeader} {ss : List Spec.Elf.Segment}
    (h : Spec.Elf.scan length lowest hs = some ss) :
    (∀ s ∈ ss, s.offset + s.fileBytes ≤ length ∧ s.fileBytes ≤ s.bytes ∧
        s.address % 4096 = 0 ∧ s.address + s.bytes ≤ 2 ^ 47) ∧
      ss.Pairwise fun a b => ∀ x, ¬ (a.address ≤ x ∧
        x < (a.address + a.bytes + 4095) / 4096 * 4096 ∧ b.address ≤ x ∧
        x < (b.address + b.bytes + 4095) / 4096 * 4096) :=
  ⟨fun s hs =>
    let l := ((Spec.Elf.scan_sound h).1 s hs).1
    ⟨l.inFile, l.fits, l.aligned, Nat.le_trans (Spec.Elf.le_pageUp _) l.inRange⟩,
    Spec.Elf.scan_pages_disjoint h⟩

-- The linked bundle cores answer as the specification does.
example (h : Spec.Bundle.Header) (length : UInt64) :
    (let w := Core.Bundle.items h.magic h.count h.total h.reserved length
     if w = 0 then none else some w.toNat) = Spec.Bundle.items? h length :=
  Refinement.Bundle.items_eq_spec h length
example (total lowest : UInt64) (es : List Spec.Bundle.Entry) :
    Refinement.Bundle.scan total lowest es =
      (Spec.Bundle.scan total.toNat lowest.toNat es).isSome :=
  Refinement.Bundle.scan_eq_spec total lowest es

-- Every item of an accepted bundle is inside it, past the table, and ends
-- before any later one begins.  A truncated bundle is refused.
example {total lowest : Nat} {es : List Spec.Bundle.Entry} {is : List Spec.Bundle.Item}
    (h : Spec.Bundle.scan total lowest es = some is) :
    (∀ i ∈ is, lowest ≤ i.offset ∧ 0 < i.length ∧ i.offset + i.length ≤ total ∧
        i.offset % 4096 = 0) ∧
      is.Pairwise fun a b => a.offset + a.length ≤ b.offset := Spec.Bundle.scan_sound h
example {h : Spec.Bundle.Header} {length : UInt64} (ht : length.toNat < h.total.toNat) :
    Spec.Bundle.items? h length = none := Spec.Bundle.items?_truncated ht

-- The linked message core answers as the specification does.
example (m : Spec.Message.Message) :
    Core.Message.pack (UInt64.ofNat m.kind) (UInt64.ofNat m.detail) =
      (Spec.Message.encode m).first := Refinement.Message.pack_eq_spec m
example (w : UInt64) : (Core.Message.detail w).toNat = w.toNat / 2 ^ 32 :=
  Refinement.Message.detail_eq_spec w
example (f : Spec.Message.Frame) :
    (Core.Message.kind f.info f.first f.second f.third f.fourth).toNat =
      ((Spec.Message.decode f).map Spec.Message.Message.kind).getD 0 :=
  Refinement.Message.kind_eq_spec f

-- The manifest validator accepts exactly the well-formed manifests.
example (words : List UInt64) (hw : words.length < 2 ^ 64) :
    (Refinement.Manifest.validate words).toNat < 2 ^ 63 ↔
      Spec.Manifest.LaidOut words ∧ (Spec.Manifest.tables words).WellFormed :=
  Refinement.Manifest.validate_iff_wellFormed words hw
example (words : List UInt64) (hw : words.length < 2 ^ 64) :
    match if Spec.Manifest.LaidOut words then (Spec.Manifest.tables words).check
      else .error .layout with
    | .ok n => (Refinement.Manifest.validate words).toNat = n ∧ n < 2 ^ 63
    | .error r => (Refinement.Manifest.validate words).toNat = 2 ^ 63 + r.code := by
  have := Refinement.Manifest.validate_eq_spec words hw
  unfold Refinement.Manifest.Agrees at this
  split <;> simp_all
example (m : Spec.Manifest.Manifest) : (∃ n, m.check = .ok n) ↔ m.WellFormed :=
  Spec.Manifest.check_iff m

-- A well-formed manifest gives an address one owner, a core no more than its
-- time, and a program nothing that carries information against the flows.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i j : Nat} {a b : Spec.Manifest.Region}
    (ha : m.regions[i]? = some a) (hb : m.regions[j]? = some b) {x : Nat}
    (hxa : a.base.toNat ≤ x ∧ x < a.base.toNat + a.length.toNat)
    (hxb : b.base.toNat ≤ x ∧ x < b.base.toNat + b.length.toNat) : i = j :=
  w.region_unique ha hb hxa hxb
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) (c : UInt64) :
    ((m.programs.filter (·.run.core == c)).map (·.run.share)).sum +
      ((m.vcpus.filter (·.run.core == c)).map (·.run.share)).sum ≤ 1000 := w.admitted c
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {p q : Nat} {a b : Spec.Manifest.Program}
    (ha : m.programs[p]? = some a) (hb : m.programs[q]? = some b) {d : Spec.Manifest.Domain}
    (hd : m.domains[a.domain.toNat]? = some d) (h : d.reach.toNat.testBit b.domain.toNat = false) :
    (∀ i write, .region i true ∈ Spec.Manifest.policyOf m p →
        .region i write ∉ Spec.Manifest.policyOf m q) ∧
      .signal q ∉ Spec.Manifest.policyOf m p ∧ .call q ∉ Spec.Manifest.policyOf m p ∧
      .call p ∉ Spec.Manifest.policyOf m q := w.undeclared ha hb hd h

-- Of a well-formed manifest's windows no two show the same name in the same color, and
-- each has pictures of its own, which its machine's side holds.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i j : Nat} {a b : Spec.Manifest.Window}
    (ha : m.windows[i]? = some a) (hb : m.windows[j]? = some b) (hn : a.name = b.name)
    (hc : a.color = b.color) : i = j := w.look_unique ha hb hn hc
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i j : Nat} {a b : Spec.Manifest.Window}
    (ha : m.windows[i]? = some a) (hb : m.windows[j]? = some b) (h : a.machine = b.machine) :
    i = j := w.window_unique ha hb h
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {a : Spec.Manifest.Window}
    (ha : m.windows[i]? = some a) :
    (∃ r, m.regions[a.pictures.toNat]? = some r ∧
      m.domainOf (m.keeper r.guest r.owner) = m.domainOf (m.keeper 1 a.machine) ∧
      a.slotLength * a.slots.toNat ≤ r.length.toNat) ∧
    ∀ (j : Nat) (b : Spec.Manifest.Window), m.windows[j]? = some b →
      a.pictures = b.pictures → i = j := w.pictures_own ha
-- What a window shows may reach the screen's program, and keys may reach a machine that hears
-- them.  The programs that see the pictures and the keys are two.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) (a : Spec.Manifest.Window)
    (ha : a ∈ m.windows) :
    Spec.Manifest.flowsTo (m.labelOf (m.keeper 1 a.machine)) (m.labelOf m.desk.screen.toNat) =
        true ∧
      (a.hears = 1 → Spec.Manifest.flowsTo (m.labelOf m.desk.input.toNat)
        (m.labelOf (m.keeper 1 a.machine)) = true) := (w.windows a ha).2.2.2.2.2
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) (d : Spec.Manifest.Desktop)
    (hd : d ∈ m.desktops) : d.screen ≠ d.input := (w.desktops d hd).2.2
-- Only a device's pool may be shared, and every device has its pool.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) {before after : List Spec.Manifest.Region}
    {r : Spec.Manifest.Region} (h : m.ramOf i = before ++ r :: after) (hr : r.use = 1) :
    k.Pool (m.picturesOf i) (Spec.Manifest.lengthOf before) r.length.toNat :=
  w.shared_is_pool hk h hr
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) (hc : k.common = false) {x : Nat}
    (hx : (x = 0 ∧ k.disk = true) ∨ (x = Spec.Board.poolSize ∧ k.network = true) ∨
      (x = Spec.Board.terminalPlace ∧ k.terminal = true) ∨
      (x = Spec.Board.entropyPlace ∧ k.entropy = true) ∨
      (x = Spec.Board.socketPlace ∧ k.sockets = true) ∨
      (x = Spec.Board.windowPlace ∧ m.picturesOf i ≠ 0)) :
    ∃ before r after, m.ramOf i = before ++ r :: after ∧
      Spec.Manifest.lengthOf before = x ∧ r.use = 1 ∧
      k.OwnPool (m.picturesOf i) x r.length.toNat := w.pool_there hk hc hx
-- The variables of a machine's firmware have a pool of their own, in every machine that keeps them.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) (hv : k.variables = true) :
    ∃ before r after, m.ramOf i = before ++ r :: after ∧
      Spec.Manifest.lengthOf before = (if k.common then 0 else Spec.Board.variablesPlace) ∧
      r.use = 1 ∧ r.length.toNat = Spec.Board.variablesPoolSize := w.variables_there hk hv
-- Devices that have one in common find it where RAM begins, or right after the variables' if there
-- are any, and all other RAM is private.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) (hc : k.common = true) :
    ∃ before r after, m.ramOf i = before ++ r :: after ∧
      Spec.Manifest.lengthOf before = k.commonPlace ∧ r.use = 1 ∧ k.served = true ∧
      m.picturesOf i = 0 ∧ r.length.toNat ≤ Spec.Board.mostCommon ∧
      (∀ x ∈ before, k.VariablesPool 0 x.length.toNat) ∧ ∀ x ∈ after, x.use = 0 :=
  w.common_there hk hc
-- Every machine has a plan, whose pools are ones a tree can state and whose board a guest can have.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) : (Spec.GuestPlan.plan m i).isSome :=
  Spec.GuestPlan.plan_isSome w hk
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) :
    (m.picturesOf i).toNat ≤ Spec.GuestPlan.windowPool m i :=
  (Spec.GuestPlan.windowPool_fits w hk).2.2.1
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {k : Spec.Manifest.Machine}
    (hk : m.machines[i]? = some k) :
    Spec.GuestPlan.commonPool m i k % 4096 = 0 ∧
      Spec.GuestPlan.commonPool m i k ≤ Spec.Board.mostCommon ∧
      (Spec.GuestPlan.commonPool m i k ≠ 0 →
        k.served = true ∧ Spec.GuestPlan.windowPool m i = 0) :=
  Spec.GuestPlan.commonPool_fits w hk
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i : Nat} {p : Spec.GuestPlan.Plan}
    (hp : Spec.GuestPlan.plan m i = some p) {start stop : UInt64} {line : List UInt8}
    (h1 : (p.board start stop line).poolsEnd ≤ start.toNat) (h2 : start.toNat ≤ stop.toNat)
    (h3 : stop.toNat ≤ Spec.Board.ramBase + p.ramSize) (h4 : line.length < 2048)
    (h5 : (0 : UInt8) ∉ line) : (p.board start stop line).Valid :=
  Spec.GuestPlan.board_valid w hp h1 h2 h3 h4 h5

-- No request of a guest reaches a sector outside its own parts of the disk and its changes, and
-- none is written that it only reads.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) (i : Nat) (use : UInt64)
    {bytes : List UInt8} {readable writable first length : Nat}
    (h : Spec.VirtioDevice.blockAction (Spec.Extent.capacity (Spec.Extent.ofManifest m i use))
          bytes readable writable = .read first length ∨
      Spec.VirtioDevice.blockAction (Spec.Extent.capacity (Spec.Extent.ofManifest m i use))
          bytes readable writable = .write first length) {n : Nat} (hn : n < length / 512)
    (changed : Bool) :
    (Spec.Extent.locate false changed (Spec.Extent.ofManifest m i use) (first + n)).isSome ∧
      ∀ write place,
        Spec.Extent.locate write changed (Spec.Extent.ofManifest m i use) (first + n) = some place →
        ∃ row ∈ m.extents, row.machine.toNat = i ∧ row.use = use ∧
          ((row.written.1 ≤ place ∧ place < row.written.2) ∨
            write = false ∧ row.first.toNat ≤ place ∧ place < row.first.toNat + row.count.toNat) ∧
          ∃ d, m.disks[row.disk.toNat]? = some d ∧ place < d.sectors.toNat := by
  have := Spec.Extent.clientSector_in_extent w i use h hn changed
  simp only [Spec.Extent.writes_iff] at this
  exact this
-- Whatever is written to other disks, another guest's or its own other one, and however often the others
-- start, a guest's disk holds what it did, ...
example {α : Type} {m : Spec.Manifest.Manifest} (w : m.WellFormed) {j : Nat} {other : UInt64}
    (s : Spec.Extent.State α) (events : List (Spec.Extent.Event α))
    (hs : ∀ i, .start i ∈ events → i ≠ j)
    (h : ∀ i use a value, .write i use a value ∈ events → (i ≠ j ∨ use ≠ other) ∧
      Spec.Extent.diskOf m i use = Spec.Extent.diskOf m j other) (sector : Nat) :
    Spec.Extent.read m (Spec.Extent.run m s events) j other sector =
      Spec.Extent.read m s j other sector :=
  Spec.Extent.others_keep w s events hs h sector
-- ... and it reads what it wrote.
example {α : Type} {m : Spec.Manifest.Manifest} (w : m.WellFormed) (s : Spec.Extent.State α)
    (i : Nat) (use : UInt64) (a b : Nat) (value : α) :
    Spec.Extent.read m (Spec.Extent.step m s (.write i use a value)) i use b =
      if a = b ∧ (Spec.Extent.locate true false (Spec.Extent.ofManifest m i use) a).isSome then
        some value
      else Spec.Extent.read m s i use b :=
  Spec.Extent.read_write w s i use a b value
-- Whatever all guests do, a system that they share holds what it did, ...
example {α : Type} {m : Spec.Manifest.Manifest} (w : m.WellFormed) {row : Spec.Manifest.Extent}
    (hr : row ∈ m.extents) (ho : row.access ≠ 0) {place : Nat}
    (hp : row.first.toNat ≤ place ∧ place < row.first.toNat + row.count.toNat)
    (s : Spec.Extent.State α) (events : List (Spec.Extent.Event α))
    (hd : ∀ i use a value, .write i use a value ∈ events →
      Spec.Extent.diskOf m i use = some row.disk) :
    (Spec.Extent.run m s events).content place = s.content place :=
  Spec.Extent.shared_keeps w hr ho hp s events hd
-- ... and a guest that starts finds it as it was, whatever it did in its earlier lives.
example {α : Type} {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i sector n : Nat} {use : UInt64}
    {e : Spec.Extent.Extent}
    (hf : Spec.Extent.find (Spec.Extent.ofManifest m i use) sector = some (e, n))
    (ho : e.access ≠ .written) (s : Spec.Extent.State α) (events : List (Spec.Extent.Event α))
    (hd : ∀ j other a value, .write j other a value ∈ events →
      Spec.Extent.diskOf m j other = Spec.Extent.diskOf m i use) :
    Spec.Extent.read m (Spec.Extent.step m (Spec.Extent.run m s events) (.start i)) i use sector =
      some (s.content (e.first + n)) :=
  Spec.Extent.start_fresh w hf ho s events hd

-- What Odo relies on of Lean-sha256 (decision D33): the core's loops compute the hash the
-- standard defines, its tables included.
example {load : Nat → UInt64} {m : List UInt8} (hm : m.length < 2 ^ 61)
    (hload : ∀ i j, j < 8 → ∀ h : 8 * i + j < m.length,
      (load i).toNat / 2 ^ (8 * (7 - j)) % 256 = m[8 * i + j].toNat) :
    LeanSha256.Refinement.hash load (.ofNat m.length) =
      [0, 1, 2, 3].map (LeanSha256.Spec.digest m).word :=
  LeanSha256.Refinement.sha256_eq_spec hload hm
example : ((LeanSha256.Spec.primesBelow 312).zip LeanSha256.Spec.constants).all (fun (p, k) =>
    (List.range 7).any fun whole =>
      let n := whole * 2 ^ 32 + k.toNat
      n ^ 3 ≤ p * 2 ^ 96 ∧ p * 2 ^ 96 < (n + 1) ^ 3) = true :=
  LeanSha256.Spec.constants_eq_cubeRoots.2.2
example : ((LeanSha256.Spec.primesBelow 20).zip LeanSha256.Spec.initial.words).all (fun (p, k) =>
    (List.range 5).any fun whole =>
      let n := whole * 2 ^ 32 + k.toNat
      n ^ 2 ≤ p * 2 ^ 64 ∧ p * 2 ^ 64 < (n + 1) ^ 2) = true :=
  LeanSha256.Spec.initial_eq_squareRoots.2

-- The manifest's rules are the kernel's.
example (a b : UInt64) (ha : a.toNat < 4) (hb : b.toNat < 4) : (a &&& b == a) =
    SeLe4n.Kernel.securityFlowsTo (System.securityLabel a) (System.securityLabel b) :=
  System.flowsTo_eq_kernel a b ha hb
example (r : Spec.Manifest.Run) (h : 0 < r.budget.toNat ∧ r.budget.toNat ≤ r.period.toNat ∧
    r.period.toNat ≤ 2 ^ 54) :
    SeLe4n.Kernel.SchedContextOps.validateSchedContextParams r.budget r.period = .ok () :=
  System.budgeted_admitted h
example (r : Spec.Manifest.Run) : (r.core.toNat < 4 ∧ r.priority.toNat < 256) ↔
    r.core.toNat < SeLe4n.Kernel.Concurrency.numCores ∧
      r.priority.toNat < SeLe4n.numPriorities := System.placed_iff_kernel r
example (a b c : SeLe4n.Kernel.SecurityLabel) :
    ¬ ((¬ SeLe4n.Kernel.securityFlowsTo a b ∧ ¬ SeLe4n.Kernel.securityFlowsTo b a) ∧
      (¬ SeLe4n.Kernel.securityFlowsTo b c ∧ ¬ SeLe4n.Kernel.securityFlowsTo c b) ∧
      (¬ SeLe4n.Kernel.securityFlowsTo a c ∧ ¬ SeLe4n.Kernel.securityFlowsTo c a)) :=
  System.no_three_apart a b c

-- A receiver gets every message a sender may send, and accepts nothing else.
example {m : Spec.Message.Message} (h : m.Valid) :
    Spec.Message.decode (Spec.Message.encode m) = some m := Spec.Message.message_roundTrip h
example {f : Spec.Message.Frame} {m : Spec.Message.Message} (h : Spec.Message.decode f = some m) :
    m.Valid ∧ Spec.Message.encode m = f := Spec.Message.decode_canonical h

-- seLe4n delivers a message of Odo's as it was sent, by its own definitions.
example (m : Spec.Message.Message) (badge : SeLe4n.Badge) (d : SeLe4n.Model.SyscallDecodeResult) :
    ∃ info, SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgInfo ⟨(Spec.Message.encode m).info⟩ =
        .ok info ∧
      let r := SeLe4n.Kernel.Architecture.returnFrameOfMessage
        (SeLe4n.Kernel.senderFrameMessage (.ok (System.sent (Spec.Message.encode m) info d))
          (some badge)) 0 0
      System.received r = Spec.Message.encode m ∧ r.x0 = badge.word :=
  System.delivered_frame m badge d

-- A seLe4n thread backs at most one vCPU.
example {a : System.VmAuthority} (wf : a.vcpuThreads.Nodup) {v w : VcpuId}
    {t : SeLe4n.ThreadId} (hv : a.vcpuThreads[v.val.toNat]? = some t)
    (hw : a.vcpuThreads[w.val.toNat]? = some t) : v = w :=
  System.VmAuthority.vcpuThread?_injective wf hv hw

/-!
## The allocators

What Odo cites of Cada (decision D19).  Cada states all that it promises in its
own `lean/CadaAudit/Surface.lean`, which Odo does not build; these are the ones
Odo's grants, slot pools and heaps rest on, so moving to a commit of Cada that
weakens one fails here.
-/

section GrantTree
open Cada Cada.BlockTree

variable {c : Config} {s s' : State}

-- The invariant holds at start and survives every call, valid or not.
example (h : start c = .ok s) : s.Invariant ∧ s.config = c ∧ s.live = [] := start_spec h
example (hs : s.Invariant) (req : Request) :
    (exec s req).1.Invariant ∧ (exec s req).1.config = s.config := exec_invariant hs req

-- Live blocks share no byte, are aligned to their size, and are inside a root.
example (hs : s.Invariant) : s.live.Pairwise fun a b =>
    a.offset + 2 ^ a.order ≤ b.offset ∨ b.offset + 2 ^ b.order ≤ a.offset := live_pairwise hs
example (hs : s.Invariant) {b : Block} (hb : b ∈ s.live) :
    b.offset % 2 ^ b.order = 0 ∧
      (∃ r ∈ s.config.roots,
        r.offset ≤ b.offset ∧ b.offset + 2 ^ b.order ≤ r.offset + 2 ^ r.order) ∧
      s.minOrder ≤ b.order := live_geometry hs hb

-- Bytes are conserved.
example (hs : s.Invariant) : (s.live.map (2 ^ ·.order)).sum + (s.free.map (2 ^ ·.order)).sum =
    (s.config.roots.map (2 ^ ·.order)).sum := bytes_conserved hs

-- What an accepted take and release do to the live blocks; splits and merges leave them.
example (hs : s.Invariant) {b : Block} (h : commit s (.take b) = .ok s') :
    s'.live.Perm (b :: s.live) ∧ s.free.Perm (b :: s'.free) := (commit_spec hs h).2.2
example (hs : s.Invariant) {b : Block} (h : commit s (.release b) = .ok s') :
    s.live.Perm (b :: s'.live) ∧ s'.free.Perm (b :: s.free) := (commit_spec hs h).2.2
example (hs : s.Invariant) {b : Block} (h : commit s (.split b) = .ok s') : s'.live = s.live :=
  (commit_spec hs h).2.2.2.1
example (hs : s.Invariant) {b : Block} (h : commit s (.merge b) = .ok s') : s'.live = s.live :=
  (commit_spec hs h).2.2.2.1

-- A release is accepted exactly for a live block; every other call that is not an
-- accepted commit changes nothing.
example (hs : s.Invariant) (b : Block) : (∃ s', release s b = .ok s') ↔ b ∈ s.live :=
  release_accepts_iff hs b
example (req : Request) : (exec s req).1 = s ∨ ∃ step,
  req = .commit step ∧ (exec s req).2 = .done :=
  exec_unchanged s req

-- A block of order `k` is refused only when no free aligned one exists, merges counted.
example (hs : s.Invariant) (k : Nat) : (∃ b s', take s k = .ok (b, s')) ↔
    s.minOrder ≤ k ∧ ∃ b : Block, b.order = k ∧ b.offset % 2 ^ b.order = 0 ∧
      (∃ r ∈ s.config.roots,
        r.offset ≤ b.offset ∧ b.offset + 2 ^ b.order ≤ r.offset + 2 ^ r.order) ∧
      ∀ l ∈ s.live, b.offset + 2 ^ b.order ≤ l.offset ∨ l.offset + 2 ^ l.order ≤ b.offset :=
  take_ok_iff hs k

-- Whatever the kernel answers, one take asks it for a bounded number of steps, and
-- changes the live blocks only by the block it returns.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) (k : Nat) :
    let d := drive call k (s.config.stepBound k) x s
    d.trace.length ≤ max (s.config.maxOrder - k) (2 ^ (k - s.config.minOrder) - 1) + 1 ∧
      d.result ≠ .error .unfinished ∧
      (∀ b, d.result = .ok b → b.order = k ∧ d.state.live.Perm (b :: s.live)) ∧
      ∀ e, d.result = .error e → d.state.live = s.live := drive_finishes call x hs k

-- A relation between tree and kernel that each call keeps holds at the end.
example {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (k fuel : Nat) {x : κ} (hs : s.Invariant) (h : R s x) :
    R (drive call k fuel x s).state (drive call k fuel x s).kernel :=
  drive_simulates call R accepted refused k hs h

-- Placement at boot refuses only what no arrangement could satisfy.
example (hc : c.Valid) (demands : List Demand) : (∃ r, place c demands = .ok r) ↔
    (∀ d ∈ demands, c.minOrder ≤ d.order) ∧
      ∀ k, ((demands.filter (k ≤ ·.order)).map (2 ^ ·.order)).sum ≤
        ((c.roots.filter (k ≤ ·.order)).map (2 ^ ·.order)).sum := place_ok_iff hc demands
example (hc : c.Valid) {demands : List Demand} {blocks : List Block}
    (hmin : ∀ d ∈ demands, c.minOrder ≤ d.order)
    (ho : blocks.map (·.order) = demands.map (·.order))
    (hd : blocks.Pairwise fun a b =>
      a.offset + 2 ^ a.order ≤ b.offset ∨ b.offset + 2 ^ b.order ≤ a.offset)
    (hi : ∀ b ∈ blocks, ∃ r ∈ c.roots,
      r.offset ≤ b.offset ∧ b.offset + 2 ^ b.order ≤ r.offset + 2 ^ r.order) :
    ∃ r, place c demands = .ok r := place_optimal hc hmin ho hd hi
example {demands : List Demand} {placed : List (Demand × Block)}
    (h : place c demands = .ok (placed, s)) :
    (placed.map (·.1)).Perm demands ∧ (∀ p ∈ placed, p.2.order = p.1.order) ∧
      s.Invariant ∧ s.config = c ∧ s.live.Perm (placed.map (·.2)) := place_spec h

-- `fits` says yes exactly when blocks of all the wanted orders are free together, in
-- any arrangement, also when other blocks are already granted.
example (hs : s.Invariant) (demands : List Demand) :
    fits s demands = .ok () ↔ (∀ d ∈ demands, s.minOrder ≤ d.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = demands.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, s.Available b := fits_ok_iff hs demands
example (b : Block) : s.Available b ↔
    b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ ∀ l ∈ s.live, b.Disjoint l := Iff.rfl

-- After a yes, taking the blocks largest first is refused by nothing but the kernel, and
-- a step it refuses loses nothing.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} (hd : ∀ e ∈ rest, e.order ≤ d.order) (h : fits s (d :: rest) = .ok ()) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ r.state.live.Perm (b :: s.live) ∧
          fits r.state rest = .ok ()) ∨
        ∃ step, r.result = .error (.failed step) ∧ r.state.live = s.live ∧
          fits r.state (d :: rest) = .ok ()) := fits_drive call x hs hd h
example (hs : s.Invariant) {demands : List Demand}
    (hd : demands.Pairwise fun a b => b.order ≤ a.order) (h : fits s demands = .ok ()) :
    ∃ x, takeAll s demands = .ok x := fits_takeAll hs hd h

-- The answer depends on the roots and the live blocks alone, and not on the list's order.
example (hs : s.Invariant) (hs' : s'.Invariant) (hc : s'.config = s.config)
    (hl : s'.live.Perm s.live) (demands : List Demand) : fits s' demands = fits s demands :=
  fits_congr hs hs' hc hl demands
example {as bs : List Demand} (h : as.Perm bs) : fits s as = fits s bs := fits_perm h

-- A merge named in idle time can be made and touches no live block.  When none is named
-- there is none to make, and with nothing live the tree is then as it started.
example (hs : s.Invariant) {p : Block} (h : nextMerge s = some p) :
    ∃ s', commit s (.merge p) = .ok s' ∧ s'.Invariant ∧ s'.config = s.config ∧
      s'.live = s.live ∧ s'.nodes + 1 = s.nodes := nextMerge_step hs h
example (h : nextMerge s = none) (p : Block) : commit s (.merge p) = .error .notFree :=
  nextMerge_none h p
example (hs : s.Invariant) (hl : s.live = []) (h : nextMerge s = none) :
    start s.config = .ok s := nextMerge_restores hs hl h

-- Every block there is, divided or not, is counted: a split makes two more and a merge
-- ends two, and there is a most that can be divided.
example (s : State) : s.blocks.length = 2 * s.nodes + s.roots.length := blocks_length s
example (hs : s.Invariant) {b : Block} (h : commit s (.split b) = .ok s') :
    s'.nodes = s.nodes + 1 := commit_nodes hs h
example (hs : s.Invariant) {b : Block} (h : commit s (.merge b) = .ok s') :
    s'.nodes + 1 = s.nodes := commit_nodes hs h
example (hs : s.Invariant) : s.nodes ≤ s.config.maxNodes := nodes_le hs

-- `splits` is exact: each planned step is a take, or a split that leaves one fewer.  It
-- answers whenever `fits` does, once no merge is left to make.
example (hs : s.Invariant) {d : Demand} {ds : List Demand} {n : Nat}
    (h : splits s (d :: ds) = .ok n) :
    (∃ b s', plan s d.order = .ok (.take b) ∧ commit s (.take b) = .ok s' ∧
      b.order = d.order ∧ splits s' ds = .ok n) ∨
    ∃ b s' m, plan s d.order = .ok (.split b) ∧ commit s (.split b) = .ok s' ∧
      n = m + 1 ∧ splits s' (d :: ds) = .ok m := splits_step hs h
example (hs : s.Invariant) {demands : List Demand} {n : Nat} (h : splits s demands = .ok n) :
    ∃ placed s', takeAll s demands = .ok (placed, s') ∧ s'.nodes = s.nodes + n :=
  splits_takeAll hs h
example (hs : s.Invariant) (hm : nextMerge s = none) {demands : List Demand}
    (h : fits s demands = .ok ()) : ∃ n, splits s demands = .ok n := splits_of_merged hs hm h
example {as bs : List Demand} (h : as.Perm bs) : splits s as = splits s bs := splits_perm h

-- A tree can be made again from its leaves, the blocks that are not divided. A list is
-- accepted exactly when its blocks are aligned, inside the roots, no smaller than the smallest
-- block, do not overlap, and cover the roots.
example (c : Config) (leaves : List Leaf) :
    (∃ s, fromBlocks c leaves = .ok s) ↔ c.Valid ∧
      (∀ l ∈ leaves, l.block.Aligned ∧ c.minOrder ≤ l.block.order ∧
        ∃ r ∈ c.roots, l.block.Inside r) ∧
      (leaves.map (·.block)).Pairwise Block.Disjoint ∧
      ∀ r ∈ c.roots, ∀ x, r.offset ≤ x → x < r.stop →
        ∃ l ∈ leaves, l.block.offset ≤ x ∧ x < l.block.stop := by
  rw [fromBlocks_accepts_iff]
  constructor
  · intro h
    refine ⟨h.valid, fun l hl => h.place _ (List.mem_map_of_mem hl), h.apart, fun r hr x h1 h2 => ?_⟩
    obtain ⟨b, hb, h3⟩ := h.cover r hr x h1 h2
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
    exact ⟨l, hl, h3⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun b hb => ?_, h3, fun r hr x h5 h6 => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      exact h2 l hl
    · obtain ⟨l, hl, h7⟩ := h4 r hr x h5 h6
      exact ⟨l.block, List.mem_map_of_mem hl, h7⟩

-- The new tree has exactly the listed blocks, the held ones live and the others free.
example {c : Config} {leaves : List Leaf} {s : State} (h : fromBlocks c leaves = .ok s) :
    s.Invariant ∧ s.config = c ∧
      s.live.Perm ((leaves.filter (·.held = true)).map (·.block)) ∧
      s.free.Perm ((leaves.filter (·.held = false)).map (·.block)) := fromBlocks_spec h

-- The leaves of a tree, in any order, give that tree back, because no two trees over the same
-- roots have the same leaves.
example (hs : s.Invariant) {leaves : List Leaf}
    (h : leaves.Perm (s.live.map (⟨·, true⟩) ++ s.free.map (⟨·, false⟩))) :
    fromBlocks s.config leaves = .ok s := fromBlocks_leaves hs h
example {t : State} (hs : s.Invariant) (ht : t.Invariant) (hc : s.config = t.config)
    (hl : s.live.Perm t.live) (hf : s.free.Perm t.free) : s = t := eq_of_leaves hs ht hc hl hf

-- One take, by `plan` or towards a chosen block, makes at most `maxOrder - k` splits, whatever
-- the kernel answers, and never both a split and a merge.
example {κ : Type} (call : κ → Step → κ × Bool) (k fuel : Nat) (x : κ) (hs : s.Invariant) :
    let d := drive call k fuel x s
    d.trace.countP (·.isSplit) ≤ s.config.maxOrder - k ∧
      (d.trace.countP (·.isSplit) = 0 ∨ merges d.trace = 0) := drive_few_splits call k fuel x hs
example {κ : Type} (call : κ → Step → κ × Bool) (b : Block) (fuel : Nat) (x : κ)
    (hs : s.Invariant) :
    let d := driveAt call b fuel x s
    d.trace.countP (·.isSplit) ≤ s.config.maxOrder - b.order ∧
      (d.trace.countP (·.isSplit) = 0 ∨ merges d.trace = 0) := driveAt_splits call b fuel x hs

-- `cheapest` needs no memory between the calls to the kernel. Where no merge is needed, its
-- step is `plan`'s. After a step towards its block that is not the take, asking again names the
-- same block, with one merge less if there was one to make.
example (hs : s.Invariant) {k : Nat} {b : Block} (h : cheapest s k = .ok (b, 0)) :
    stepAt s b = plan s k := cheapest_plan hs h
example (hs : s.Invariant) {k n : Nat} {b : Block} {step : Step}
    (h : cheapest s k = .ok (b, n)) (hst : stepAt s b = .ok step)
    (hc : commit s step = .ok s') (hno : ∀ c, step ≠ .take c) :
    cheapest s' k = .ok (b, n - 1) := cheapest_stays hs h hst hc hno

-- `planCheapest` is both calls in one. It refuses when `plan` does. The loop that asks it before
-- every step is the loop towards the block that `cheapest` names at the start.
example (k : Nat) : planCheapest s k =
    match cheapest s k with
    | .ok (b, _) => stepAt s b
    | .error r => .error r := rfl
example (hs : s.Invariant) (k : Nat) (r : Refusal) :
    planCheapest s k = .error r ↔ plan s k = .error r := planCheapest_refuses_iff hs k r
example {κ : Type} (call : κ → Step → κ × Bool) (k fuel : Nat) (x : κ) :
    driveBy plan call k fuel x s = drive call k fuel x s := (drive_eq_driveBy call k fuel x s).symm
example {κ : Type} (call : κ → Step → κ × Bool) (fuel : Nat) (x : κ) (hs : s.Invariant)
    {k n : Nat} {b : Block} (h : cheapest s k = .ok (b, n)) :
    driveBy planCheapest call k fuel x s = driveAt call b fuel x s :=
  driveCheapest_eq call fuel x hs h

-- So what is said of `drive` holds for that loop: the bound on splits, `fits`, `splits`, and
-- any relation with a kernel.
example {κ : Type} (call : κ → Step → κ × Bool) (k fuel : Nat) (x : κ) (hs : s.Invariant) :
    let d := driveBy planCheapest call k fuel x s
    d.trace.countP (·.isSplit) ≤ s.config.maxOrder - k ∧
      (d.trace.countP (·.isSplit) = 0 ∨ merges d.trace = 0) :=
  driveCheapest_few_splits call k fuel x hs
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} (hd : ∀ e ∈ rest, e.order ≤ d.order) (h : fits s (d :: rest) = .ok ()) :
    let r := driveBy planCheapest call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ r.state.live.Perm (b :: s.live) ∧
          fits r.state rest = .ok ()) ∨
        ∃ step, r.result = .error (.failed step) ∧ r.state.live = s.live ∧
          fits r.state (d :: rest) = .ok ()) := fits_driveCheapest call x hs hd h
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} {n : Nat} (h : splits s (d :: rest) = .ok n) :
    let r := driveBy planCheapest call d.order (s.config.stepBound d.order) x s
    (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
        ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) :=
  splits_driveCheapest call x hs h
example {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (k fuel : Nat) {x : κ} (hs : s.Invariant) (h : R s x) :
    R (driveBy planCheapest call k fuel x s).state
      (driveBy planCheapest call k fuel x s).kernel :=
  driveCheapest_simulates call R accepted refused k hs h

-- `mostSplits` is a number of splits that is always enough. It is `splits` where that accepts.
-- Otherwise it is at most what can still be divided, and at most `maxOrder - order` over the
-- demands: exactly, it counts from the largest free block and not from the largest root.
example (ds : List Demand) : mostSplits s ds =
    match splits s ds with
    | .ok n => n
    | .error _ => min (s.config.maxNodes - s.nodes)
        (ds.map fun d => s.free.foldr (fun b m => max b.order m) 0 - d.order).sum := rfl
example (hs : s.Invariant) (ds : List Demand) :
    match splits s ds with
    | .ok n => mostSplits s ds = n
    | .error _ => mostSplits s ds ≤ s.config.maxNodes - s.nodes ∧
        mostSplits s ds ≤ (ds.map fun d => s.config.maxOrder - d.order).sum := mostSplits_le hs ds

-- `splitsLeft` counts the splits that taking the demands one after the other makes. The number is
-- enough for it with either loop, and the demands may be in any order.
example (next : State → Nat → Except Refusal Step) (d : Demand) (rest : List Demand) :
    splitsLeft next s [] = 0 ∧ splitsLeft next s (d :: rest) =
      let r := driveBy next (fun _ _ => ((), true)) d.order (s.config.stepBound d.order) () s
      r.trace.countP (·.isSplit) + splitsLeft next r.state rest := ⟨rfl, rfl⟩
example (hs : s.Invariant) (ds : List Demand) :
    splitsLeft plan s ds ≤ mostSplits s ds ∧ splitsLeft planCheapest s ds ≤ mostSplits s ds :=
  splitsLeft_le hs ds

-- It stays enough whatever the kernel answers. If `n` is enough for the list, then after one
-- take, which made some splits, the rest `m` of `n` is enough for the rest of the list. After a
-- failure of the kernel the demand is still on the list. `made` leaves out the refused step.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} {n : Nat} (h : splitsLeft plan s (d :: rest) ≤ n) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧ ∃ m, r.made.countP (·.isSplit) + m = n ∧
      match r.result with
      | .error (.failed _) => splitsLeft plan r.state (d :: rest) ≤ m
      | _ => splitsLeft plan r.state rest ≤ m := enough_drive call x hs h
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} {n : Nat} (h : splitsLeft planCheapest s (d :: rest) ≤ n) :
    let r := driveBy planCheapest call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧ ∃ m, r.made.countP (·.isSplit) + m = n ∧
      match r.result with
      | .error (.failed _) => splitsLeft planCheapest r.state (d :: rest) ≤ m
      | _ => splitsLeft planCheapest r.state rest ≤ m := enough_driveCheapest call x hs h

-- Every block that a tree over these roots can have, divided or not, has a number. Two blocks
-- never share one, and the numbers are exactly those below `2 * maxNodes` and the number of
-- roots. The number depends on the roots and the smallest order alone.
example (b : Block) : c.Places b ↔
    b.Aligned ∧ c.minOrder ≤ b.order ∧ ∃ r ∈ c.roots, b.Inside r := Iff.rfl
example (hc : c.Valid) {a b : Block} (ha : c.Places a) (hb : c.Places b)
    (h : c.number a = c.number b) : a = b := number_inj hc ha hb h
example {b : Block} (hb : c.Places b) : c.number b < 2 * c.maxNodes + c.roots.length :=
  number_lt hb
example (hc : c.Valid) {n : Nat} (hn : n < 2 * c.maxNodes + c.roots.length) :
    ∃ b, c.Places b ∧ c.number b = n := number_onto hc hn
example (hs : s.Invariant) : (s.blocks.map s.config.number).Nodup := s.numbers_nodup hs
example (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    s.config.number b < 2 * s.config.maxNodes + s.roots.length := s.number_lt hs hb

-- In root `r` it is the number of all blocks of the roots before `r`, then of the larger blocks
-- of `r`, and then of those of its order below it.
example (m : Nat) (b r : Block) (rest : List Block) : numberFrom m b (r :: rest) =
    if b.Inside r then 2 ^ (r.order - b.order) - 1 + (b.offset - r.offset) / 2 ^ b.order
    else 2 ^ (r.order - m + 1) - 1 + numberFrom m b rest := rfl
example (b : Block) : c.number b = numberFrom c.minOrder b c.roots := rfl

-- The halves of a block that can be divided have neighbouring numbers.
example (hc : c.Valid) {b : Block} (hb : c.Places b) (hm : c.minOrder < b.order) :
    c.number b.upper = c.number b.lower + 1 := number_halves hc hb hm
example (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) (hm : s.minOrder < b.order) :
    s.config.number b.upper = s.config.number b.lower + 1 := s.number_halves hs hb hm

-- A tree can also be made again from all its blocks, divided ones too. A list is accepted exactly
-- when some tree over the roots has these blocks, each of them once. So one that lacks a divided
-- block is refused, although its leaves cover the roots.
example (c : Config) (list : List Leaf) :
    (∃ s, fromAllBlocks c list = .ok s) ↔
      ∃ s : State, s.Invariant ∧ s.config = c ∧ s.blocks.Perm (list.map (·.block)) :=
  fromAllBlocks_accepts_iff c list

-- The new tree has these blocks. Its live blocks are the leaves marked held, and its free blocks
-- the other leaves. A leaf is a block of the list that no other one is inside of, and how a
-- divided block is marked does not matter.
example {list : List Leaf} (h : fromAllBlocks c list = .ok s) :
    s.Invariant ∧ s.config = c ∧ s.blocks.Perm (list.map (·.block)) ∧
      (∀ b, b ∈ s.live ↔ ⟨b, true⟩ ∈ list ∧ ∀ l ∈ list, l.block.Inside b → l.block = b) ∧
      (∀ b, b ∈ s.free ↔ ⟨b, false⟩ ∈ list ∧ ∀ l ∈ list, l.block.Inside b → l.block = b) :=
  fromAllBlocks_spec h

-- The blocks of a tree, in any order, give that tree back, if its live blocks are marked held
-- and its free blocks are not.
example (hs : s.Invariant) {list : List Leaf} (hb : s.blocks.Perm (list.map (·.block)))
    (hl : ∀ b ∈ s.live, ⟨b, true⟩ ∈ list) (hf : ∀ b ∈ s.free, ⟨b, false⟩ ∈ list) :
    fromAllBlocks s.config list = .ok s := fromAllBlocks_blocks hs hb hl hf

end GrantTree

section GrantTreeThatRuns
open Cada Cada.Core.BlockTree

variable (p : Core.BlockTree.BlockTree)

-- It starts exactly the valid configurations that are within its limits and fit.
example (mn n len : UInt64) (s : Roots len) : (start mn n len s).read 0 = 0 ↔
    (configIn s.mem mn n).Valid ∧ Supported (configIn s.mem mn n) ∧
      wordsOf (configIn s.mem mn n) ≤ len.toNat := (start_eq mn n len s).1
example (mn n len : UInt64) (s : Roots len) (h : (start mn n len s).read 0 = 0) :
    ∃ p : Core.BlockTree.BlockTree, p.mem = start mn n len s ∧
      BlockTree.start (configIn s.mem mn n) = .ok p.state := (start_eq mn n len s).2 h
example (c : BlockTree.Config) : Supported c ↔
    c.roots.length ≤ 65536 ∧ ∀ r ∈ c.roots, r.order ≤ 63 ∧ r.order - c.minOrder ≤ 30 := Iff.rfl

-- Each call, and any sequence of them, does what the specification does.
example (o : UInt64) :
    BlockTree.exec p.state (.plan o.toNat) = ((plan p o).state, (plan p o).planReply) :=
  plan_eq p o
example (kind off ord : UInt64) :
    BlockTree.exec p.state (.commit (stepOf kind ⟨off.toNat, ord.toNat⟩)) =
      ((commit p kind off ord).state, (commit p kind off ord).commitReply) :=
  commit_eq p kind off ord
example (o : UInt64) : match (take p o).takeReply with
    | .ok b => BlockTree.take p.state o.toNat = .ok (b, (take p o).state)
    | .error r => BlockTree.take p.state o.toNat = .error r ∧ (take p o).state = p.state :=
  take_eq p o
example (cs : List Call) : (cs.foldl Call.run p).state =
    cs.foldl (fun s c => (BlockTree.exec s c.request).1) p.state := run_eq cs p
example (len a n : UInt64) (s : Tail len) {c : BlockTree.Config}
    (hp : BlockTree.start c = .ok s.tree.state) (hf : fitsAt len a n s) :
    let ds := demandsAt s.tree.mem a.toNat n.toNat
    let q := place len a n s
    (q.mem.read 0 = 0 ∧ ∃ placed, BlockTree.place c ds = .ok (placed, q.state) ∧
        ∀ x ∈ placed, (q.mem.read (a.toNat + 2 * x.1.tag + 1)).toNat = x.2.offset) ∨
      (q.mem.read 0 ≠ 0 ∧ ∃ r, BlockTree.place c ds = .error r) := place_eq len a n s hp hf
example : BlockTree.exec p.state .planMerge = ((planMerge p).state, (planMerge p).planMergeReply) :=
  planMerge_eq p
example (c : Wanted) (ds : List BlockTree.Demand) : Tallies c ds ↔
    (∀ d ∈ ds, d.order < 64) ∧
      ∀ k < 64, (c.mem.read k).toNat = (ds.filter fun d => d.order = k).length := Iff.rfl
example (c : Wanted) {ds : List BlockTree.Demand} (h : Tallies c ds) :
    BlockTree.fits p.state ds =
      if fitsAll p c = 0 then .ok () else .error (refusalOf (fitsAll p c).toNat) := fits_eq p c h

-- The same numbers give the splits, and one more call the blocks that are divided.
example (c : Wanted) {ds : List BlockTree.Demand} (h : Tallies c ds) :
    BlockTree.splits p.state ds =
      if (splitsAll p c).toNat < 2 ^ 63 then .ok (splitsAll p c).toNat
      else .error (refusalOf ((splitsAll p c).toNat - 2 ^ 63)) := splits_eq p c h
example : (dividedAll p).toNat = p.state.nodes := divided_eq p

-- The most blocks that this tree can ever have divided is the specification's.
example : (mostDividedAll p).toNat = p.state.config.maxNodes := mostDivided_eq p
example (c : BlockTree.Config) :
    c.maxNodes = (c.roots.map fun r => 2 ^ (r.order - c.minOrder) - 1).sum := rfl

-- A leaf is two words: its offset, and twice its order, plus 1 if it is held.
example (n : UInt64) (c : Leaves n) : listed c.mem n.toNat =
    (List.range n.toNat).map fun i =>
      ⟨⟨(c.mem.read (2 * i)).toNat, (c.mem.read (2 * i + 1)).toNat / 2⟩,
        (c.mem.read (2 * i + 1)).toNat % 2 = 1⟩ := rfl

-- Making a tree again from its leaves: on a fresh tree the core accepts the lists the
-- specification does and leaves the same state, and a refusal has the same reason.
example (n : UInt64) (c : Leaves n) {cfg : BlockTree.Config}
    (hp : BlockTree.start cfg = .ok p.state) :
    match BlockTree.fromBlocks cfg (listed c.mem n.toNat) with
    | .ok s => (rebuildAll n c p).mem.read 0 = 0 ∧ (rebuildAll n c p).state = s
    | .error .gap => (rebuildAll n c p).mem.read 0 = 7
    | .error _ => (rebuildAll n c p).mem.read 0 = 4 := by
  have h := rebuild_eq n c p hp
  unfold Rebuilt at h
  split at h <;> simp_all

-- So the leaves of any tree that can be reached give the compiled core that tree back.
example (n : UInt64) (c : Leaves n) {s : BlockTree.State} (hs : s.Invariant)
    (hp : BlockTree.start s.config = .ok p.state)
    (hl : (listed c.mem n.toNat).Perm s.leaves) :
    (rebuildAll n c p).mem.read 0 = 0 ∧ (rebuildAll n c p).state = s :=
  rebuild_restores n c p hs hp hl

-- The next step towards the cheapest block, in one call that keeps nothing.
example (o : UInt64) : (planCheapest p o).state = p.state ∧
    BlockTree.planCheapest p.state o.toNat = (planCheapest p o).stepReply := planCheapest_eq p o

-- The number of splits that is always enough. It refuses nothing.
example (c : Wanted) {ds : List BlockTree.Demand} (h : Tallies c ds) :
    (mostSplitsAll p c).toNat = BlockTree.mostSplits p.state ds := mostSplits_eq p c h

-- The number of a block, or all ones for what cannot be a block of the tree.
example (off ord : UInt64) :
    (if numberAt p off ord = 0xffffffffffffffff then none else some (numberAt p off ord).toNat) =
      if p.state.config.Places ⟨off.toNat, ord.toNat⟩ then
        some (p.state.config.number ⟨off.toNat, ord.toNat⟩) else none := number_eq p off ord

-- The same from all blocks, divided ones too, listed in the same way.
example (n : UInt64) (c : Leaves n) {cfg : BlockTree.Config}
    (hp : BlockTree.start cfg = .ok p.state) :
    match BlockTree.fromAllBlocks cfg (listed c.mem n.toNat) with
    | .ok s => (rebuildBlocks n c p).mem.read 0 = 0 ∧ (rebuildBlocks n c p).state = s
    | .error .gap => (rebuildBlocks n c p).mem.read 0 = 7
    | .error _ => (rebuildBlocks n c p).mem.read 0 = 4 := by
  have h := rebuildBlocks_eq n c p hp
  unfold Rebuilt at h
  split at h <;> simp_all
example (n : UInt64) (c : Leaves n) {s : BlockTree.State} (hs : s.Invariant)
    (hp : BlockTree.start s.config = .ok p.state)
    (hb : s.blocks.Perm ((listed c.mem n.toNat).map (·.block)))
    (hl : ∀ b ∈ s.live, ⟨b, true⟩ ∈ listed c.mem n.toNat)
    (hf : ∀ b ∈ s.free, ⟨b, false⟩ ∈ listed c.mem n.toNat) :
    (rebuildBlocks n c p).mem.read 0 = 0 ∧ (rebuildBlocks n c p).state = s :=
  rebuildBlocks_restores n c p hs hp hb hl hf

end GrantTreeThatRuns

section SlotPool
open Cada Cada.Pool

variable {s s' : State}

-- A slot is handed out only when nobody holds it, and no other slot changes.
example {h : Handle} (e : take s = .ok (h, s')) : (¬ ∃ g, s.slots[h.index]? = some (.live g)) ∧
    s'.slots[h.index]? = some (.live h.generation) ∧
    ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := take_exclusive e

-- Free, live, closed and retired slots add up to the capacity.  In a pool on which `close`
-- was never called no slot is closed, so the other three do.
example : s.freeCount + s.liveCount + s.closedCount + s.retiredCount = s.slots.length :=
  counts_conserved s
example {kind : Kind} {n f : Nat} (h : start kind n f = .ok s) (reqs : List Request)
    (hn : ∀ x, .close x ∉ reqs) :
    (run s reqs).freeCount + (run s reqs).liveCount + (run s reqs).retiredCount = n :=
  counts_without_close h reqs hn

-- A handle given back is refused for ever, and never issued again.
example {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (hh : s.Holds h) (e : release s h.index = .ok s')
    (reqs : List Request) : resolve (run s' reqs) h = .error .stale ∧
      releaseHandle (run s' reqs) h = .error .stale := stale_refused hk hh e reqs
example {s₁ s₂ : State} {h h' : Handle} {l : Nat} (hk : s.kind = .tagged l)
    (e : take s = .ok (h, s₁))
    (reqs : List Request) (e' : take (run s₁ reqs) = .ok (h', s₂)) : h ≠ h' :=
  handles_never_repeat hk e reqs e'

-- With every generation there is, no slot is out of service before 2^48 releases.
example {n : Nat} (h : start (.tagged (2 ^ 48 - 1)) n = .ok s) (reqs : List Request)
    (hr : releases s reqs < 2 ^ 48) : (run s reqs).retiredCount = 0 := no_retirement_before h reqs hr

-- A run is slots side by side in one group of 64, none of them held before, and no other
-- slot changes.  It is refused only for its length or when no group has such a run.
example (n i : Nat) : s.FreeRun n i ↔
    i % 64 + n ≤ 64 ∧ ∀ t < n, (s.slots[i + t]?).any Slot.isFree = true := Iff.rfl
example {n : Nat} {hs : List Handle} (e : takeRun s n = .ok (hs, s')) :
    ∃ i, hs.map (·.index) = List.range' i n ∧ i % 64 + n ≤ 64 ∧
      (∀ h ∈ hs, ¬ s.Live h.index ∧ s'.Holds h) ∧
      (∀ j, j < i ∨ i + n ≤ j → s'.slots[j]? = s.slots[j]?) ∧ ∀ j < i, ¬ s.FreeRun n j :=
  takeRun_spec e
example (n : Nat) (r : Refusal) : takeRun s n = .error r ↔
    (¬ (0 < n ∧ n ≤ 64) ∧ r = .badRun) ∨
      ((0 < n ∧ n ≤ 64) ∧ (∀ i, ¬ s.FreeRun n i) ∧ r = .exhausted) := takeRun_refuses_iff s n r

-- Emptying a pool leaves no slot held, and every handle from before is refused for ever.
example : (releaseAll s).kind = s.kind ∧ (releaseAll s).capacity = s.capacity ∧
    (releaseAll s).liveCount = 0 ∧
    (releaseAll s).freeCount + (releaseAll s).closedCount + (releaseAll s).retiredCount =
      s.capacity ∧
    ∀ i, ¬ s.Live i → (releaseAll s).slots[i]? = s.slots[i]? := releaseAll_spec s
example {s₁ : State} {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (e : take s = .ok (h, s₁))
    (before after : List Request) :
    resolve (run (releaseAll (run s₁ before)) after) h = .error .stale ∧
      releaseHandle (run (releaseAll (run s₁ before)) after) h = .error .stale :=
  releaseAll_refuses hk e before after

-- A held slot can be closed instead.  Its handle is then refused for ever, and the slot is
-- not handed out, whatever other calls are made, until `reuse` is given that handle.
example (h : Handle) : (∃ s', close s h = .ok s') ↔ (∃ l, s.kind = .tagged l) ∧ s.Holds h :=
  close_accepts_iff s h
example (h : Handle) : (∃ s', reuse s h = .ok s') ↔ (∃ l, s.kind = .tagged l) ∧ s.Closed h :=
  reuse_accepts_iff s h
example {h : Handle} (e : close s h = .ok s') :
    s.Holds h ∧ s'.Closed h ∧ ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := close_exact e
example {h : Handle} (reqs : List Request) (hc : s.Closed h) (hn : .reuse h ∉ reqs) :
    (run s reqs).Closed h := closed_stays reqs s hc hn
example {h h' : Handle} (hc : s.Closed h) (reqs : List Request) (hn : .reuse h ∉ reqs)
    (e : take (run s reqs) = .ok (h', s')) : h'.index ≠ h.index := closed_not_taken hc reqs hn e
example {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (hc : s.Closed h) (reqs : List Request) :
    resolve (run s reqs) h = .error .stale ∧ releaseHandle (run s reqs) h = .error .stale ∧
      close (run s reqs) h = .error .stale := closed_refuses hk hc reqs

-- `nextUsed` finds the first slot from `i` on that is held or closed, with its handle.
example (i : Nat) :
    match nextUsed s i with
    | .held h => i ≤ h.index ∧ s.Holds h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .closed h => i ≤ h.index ∧ s.Closed h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .none => ∀ j, i ≤ j → ¬ s.Used j
    | _ => False := nextUsed_spec s i

end SlotPool

section SlotPoolThatRuns
open Cada Cada.Core.Pool

variable (p : Core.Pool.Pool)

-- Each call, and any sequence of them, does what the specification does.
example (c b f l n : UInt64) (s : Storage c b f l) :
    Pool.start (.tagged l.toNat) c.toNat f.toNat = .ok (start c b f l n s).state ∧
      (start c b f l n s).limit = b.toNat ∧ (start c b f l n s).name = n.toNat :=
  start_eq c b f l n s
example : Pool.exec p.state .take = ((take p).state, (take p).takeReply) := take_eq p
example (n : UInt64) : Pool.exec p.state (.takeMany (min n.toNat p.limit)) =
    ((takeMany p n).state, (takeMany p n).takeManyReply) := takeMany_eq p n
example (n : UInt64) : Pool.exec p.state (.takeRun (if n.toNat ≤ p.limit then n.toNat else 0)) =
    ((takeRun p n).state, (takeRun p n).takeRunReply) := takeRun_eq p n
example (h : UInt64) : Pool.exec p.state (.resolve (.decode h.toNat)) =
    ((resolve p h).state, (resolve p h).resolveReply) := resolve_eq p h
example (h : UInt64) : Pool.exec p.state (.releaseHandle (.decode h.toNat)) =
    ((releaseHandle p h).state, (releaseHandle p h).releaseHandleReply) := releaseHandle_eq p h
example (cs : List Call) : (cs.foldl Call.run p).state =
    Pool.run p.state (cs.map (Call.request p.limit)) := run_eq cs p
example : Pool.exec p.state .releaseAll = ((releaseAll p).state, (releaseAll p).releaseAllReply) :=
  releaseAll_eq p
example {h : UInt64} {s : Pool.State} (e : Pool.take p.state = .ok (.decode h.toNat, s))
    (before after : List Call) :
    let q := before.foldl Call.run (take p)
    (resolve (after.foldl Call.run (releaseAll q)) h).resolveReply = .refused .stale :=
  releaseAll_handle_stale p e before after
example (h : UInt64) : Pool.exec p.state (.close (.decode h.toNat)) =
    ((close p h).state, (close p h).closeReply) := close_eq p h
example (h : UInt64) : Pool.exec p.state (.reuse (.decode h.toNat)) =
    ((reuse p h).state, (reuse p h).reuseReply) := reuse_eq p h
example (i : UInt64) : Pool.exec p.state (.nextUsed i.toNat) =
    ((nextUsed p i).state, (nextUsed p i).nextUsedReply) := nextUsed_eq p i
example (i : UInt64) : (nextUsed p i).state = p.state ∧
    match (nextUsed p i).nextUsedReply with
    | .held h => i.toNat ≤ h.index ∧ p.state.Holds h ∧
        ∀ j, i.toNat ≤ j → j < h.index → ¬ p.state.Used j
    | .closed h => i.toNat ≤ h.index ∧ p.state.Closed h ∧
        ∀ j, i.toNat ≤ j → j < h.index → ¬ p.state.Used j
    | .none => ∀ j, i.toNat ≤ j → ¬ p.state.Used j
    | _ => False := nextUsed_first p i

-- A pool has a name, fixed at its start.  Any sequence of calls, with tickets or without,
-- does what the specification of a pool with a name does.
example : p.named = ⟨p.name, p.state⟩ := rfl
example (cs : List NamedCall) :
    (cs.foldl NamedCall.run p).named = p.named.run (cs.map (NamedCall.request p.limit)) :=
  named_run_eq cs p

-- A ticket with another name is refused for ever, whatever is asked with it, and no slot
-- changes.
example (c b f l n : UInt64) (s : Storage c b f l) (cs : List NamedCall) (a : Pool.Access)
    {name : UInt64} (hn : name ≠ n) (h : UInt64) :
    let q := cs.foldl NamedCall.run (start c b f l n s)
    let r := (NamedCall.present a name h).run q
    (NamedCall.present a name h).reply r = .refused .stale ∧ r.state = q.state :=
  other_name_stale c b f l n s cs a hn h

-- How each call changes the numbers of held and of closed slots.  Its answer says it.
example (s s' : Pool.State) (req : Pool.Request) (reply : Pool.Reply) :
    Pool.Counted s s' req reply ↔ match req, reply with
    | .take, .taken hs | .takeMany _, .taken hs | .takeRun _, .taken hs =>
      s'.liveCount = s.liveCount + hs.length ∧ s'.closedCount = s.closedCount
    | .release _, .done | .releaseHandle _, .done =>
      s'.liveCount + 1 = s.liveCount ∧ s'.closedCount = s.closedCount
    | .releaseMany _, .released n =>
      s'.liveCount + n = s.liveCount ∧ s'.closedCount = s.closedCount
    | .close _, .done => s'.liveCount + 1 = s.liveCount ∧ s'.closedCount = s.closedCount + 1
    | .reuse _, .done => s'.liveCount = s.liveCount ∧ s'.closedCount + 1 = s.closedCount
    | .releaseAll, .done => s'.liveCount = 0 ∧ s'.closedCount = s.closedCount
    | _, _ => s' = s := Iff.rfl
example (c : NamedCall) :
    match (c.request p.limit).reaching p.name with
    | some req => Pool.Counted p.state (c.run p).state req (c.reply (c.run p))
    | none => (c.run p).state = p.state := call_counts p c

-- A pool with more slots than are held and closed at once never refuses a `take`, as long as
-- there were fewer releases than a slot has generations: 2^48 with every one there is.
example (c b f l n : UInt64) (s : Storage c b f l) (cs : List NamedCall)
    (hr : Pool.releases (start c b f l n s).state
      ((cs.map (NamedCall.request b.toNat)).filterMap (Pool.NamedRequest.reaching n.toNat)) <
      l.toNat + 1 - f.toNat)
    (hn : (cs.foldl NamedCall.run (start c b f l n s)).state.liveCount +
      (cs.foldl NamedCall.run (start c b f l n s)).state.closedCount < c.toNat) :
    ∃ h, (take (cs.foldl NamedCall.run (start c b f l n s))).takeReply = .taken [h] :=
  take_never_refuses c b f l n s cs hr hn

end SlotPoolThatRuns

section RegionHeap
open Cada Cada.Heap

variable {s s' : State}

-- Live allocations share no byte and are inside the region.
example (hs : s.Invariant) : s.live.Pairwise fun a b =>
    a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset := live_pairwise hs
example (hs : s.Invariant) {a : Span} (h : a ∈ s.live) : ∃ r ∈ s.config.region.roots,
    r.offset ≤ a.offset ∧ a.offset + a.size ≤ r.offset + 2 ^ r.order := live_inside hs h

-- An allocation is large enough, aligned, and the only change to the live ones.
example (hs : s.Invariant) {size align : Nat} {a : Span}
    (h : alloc s size align = .ok (a, s')) : s'.Invariant ∧ s'.config = s.config ∧
      s'.live.Perm (a :: s.live) ∧ size ≤ a.size ∧ align ∣ a.offset := alloc_spec hs h
example {size : Nat} {a : Span} (hpos : 0 < size) (hmax : size ≤ 4096)
    (h : alloc s size 8 = .ok (a, s')) : a.size = (size + 8 - 1) / 8 * 8 :=
  alloc_small_exact hpos hmax h

-- A free is accepted exactly for a live allocation's first byte.
example (hs : s.Invariant) (o : Nat) : (∃ s', free s o = .ok s') ↔ ∃ a ∈ s.live, a.offset = o :=
  free_accepts_iff hs o

-- A request inside its class's budget succeeds.
example (hs : s.Invariant) {size align c : Nat} (hr : route s.config size align = .ok (.small c))
    (hb : s.liveInClass c < s.config.budget c) : ∃ a s', alloc s size align = .ok (a, s') :=
  alloc_within_budget hs hr hb

end RegionHeap

section RegionHeapThatRuns
open Cada Cada.Core.Heap

variable {h : Core.Heap.Heap} {s : Heap.State}

-- Each call, and any sequence of them, does what the specification does.
example (ao len : UInt64) (s : Fresh len) :
    let cfg := configIn ao len s
    let m := start ao len s
    (m.read 0 = 0 ∧ ∃ h : Core.Heap.Heap, h.tree.mem = m ∧
      ∃ st, Heap.start cfg = .ok st ∧ h.Stands st) ∨
    (m.read 0 = 1 ∧ ¬ (cfg.Valid ∧ 9 ≤ cfg.region.minOrder ∧ cfg.alignOrder ≤ 63)) ∨
    (m.read 0 = 6 ∧ len.toNat < wordsOf s) ∨
    (m.read 0 = 7 ∧ Heap.start cfg = .error .budgetsDoNotFit) := start_eq ao len s
example (hs : h.Stands s) (size align : UInt64) :
    let x := Heap.exec s (.alloc size.toNat align.toNat)
    (alloc h size align).Stands x.1 ∧ allocReply (alloc h size align).tree.mem = x.2 :=
  alloc_eq hs size align
example (hs : h.Stands s) (off : UInt64) :
    let x := Heap.exec s (.free off.toNat)
    (free h off).Stands x.1 ∧ freeReply (free h off).tree.mem = x.2 := free_eq hs off
example (hs : h.Stands s) (off : UInt64) :
    let x := Heap.exec s (.usableSize off.toNat)
    (usableSize h off).Stands x.1 ∧ sizeReply (usableSize h off).tree.mem = x.2 :=
  usableSize_eq hs off
example (hs : h.Stands s) (cs : List Call) : (cs.foldl Call.run h).Stands
    (cs.foldl (fun s c => (Heap.exec s c.request).1) s) := run_eq hs cs

end RegionHeapThatRuns

/-!
## The gzip decoder

What Odo relies on of Lean-gz (decision D23), about the decoder that runs.  Lean-gz
states all that it promises in its own `lean/LeanGz/Promises.lean`.  Odo makes one
call for each decode, so these are the promises for one call, spelled out.
-/

section GzipDecoder
open LeanGz

variable {input : List UInt8} {capacity limit : Nat} {before : Memory}

-- The work area is the array `lean_gz::WORK_WORDS` long.
example : gunzipDecoder.workWords = 3128 := rfl

-- The answer is the specification's: `more` exactly when there is another byte after
-- `limit`, and otherwise how the specification ends.  Up to the length it names, the
-- output holds the specification's bytes.
example (hi : input.length < 2 ^ 63) (hc : capacity < 2 ^ 63) (hl : limit < 2 ^ 64) :
    let o := gunzipDecoder.call true input capacity limit before
    let r := gunzip capacity input
    (o.answer = if limit < r.bytes.size then .more limit
      else match r.ending with
        | .ok consumed => .done consumed r.bytes.size
        | .error why => .refused why) ∧
      ∀ w, (o.answer = .more w ∨ ∃ consumed, o.answer = .done consumed w) →
        ∀ p, p < w → o.after.output p = r.bytes.getD p 0 := by
  intro o r
  obtain ⟨answer, bytes⟩ :=
    gunzip_keeps.exact input capacity limit before ⟨hi, hc, by simpa using hl⟩
  refine ⟨answer, fun w hw => bytes w ?_⟩
  rcases hw with hw | ⟨_, hw⟩ <;> exact hw ▸ rfl

-- Every load is inside the input or the work area, or of a byte of the output this call
-- has stored.  Every store is inside the output or the work area.
example (hi : input.length < 2 ^ 63) (hc : capacity < 2 ^ 63) (hl : limit < 2 ^ 64)
    {earlier later : List Access} {a : Access}
    (h : (gunzipDecoder.call true input capacity limit before).accesses = earlier ++ a :: later) :
    match a.region, a.store with
    | .input, false => a.start + a.length ≤ input.length
    | .input, true => False
    | .output, false => ∀ p, a.start ≤ p ∧ p < a.start + a.length →
        ∃ w ∈ earlier, w.region = .output ∧ w.store ∧ w.start ≤ p ∧ p < w.start + w.length
    | .output, true => a.start + a.length ≤ capacity
    | .work, _ => a.start + a.length ≤ 25024 := by
  have := gunzip_keeps.in_bounds input capacity [limit] before ⟨hi, hc, by simpa using hl⟩
    earlier a later (by simpa [Decoder.calls, Decoder.goOn] using h)
  exact this

-- A byte of the output or a word of the work area that changed was stored to.
example (hi : input.length < 2 ^ 63) (hc : capacity < 2 ^ 63) (hl : limit < 2 ^ 64) :
    let o := gunzipDecoder.call true input capacity limit before
    (∀ p, o.after.output p ≠ before.output p → ∃ a ∈ o.accesses,
      a.region = .output ∧ a.store ∧ a.start ≤ p ∧ p < a.start + a.length) ∧
    ∀ i, o.after.work i ≠ before.work i → ∃ a ∈ o.accesses,
      a.region = .work ∧ a.store ∧ ∃ p, (a.start ≤ p ∧ p < a.start + a.length) ∧ p / 8 = i :=
  gunzip_keeps.changes_are_stores true input capacity limit before ⟨hi, hc, by simpa using hl⟩

-- An accepted file leaves the output past its last byte as it was.
example (hi : input.length < 2 ^ 63) (hc : capacity < 2 ^ 63) (hl : limit < 2 ^ 64)
    {consumed written p : Nat}
    (h : (gunzipDecoder.call true input capacity limit before).answer = .done consumed written)
    (hp : written ≤ p) :
    (gunzipDecoder.call true input capacity limit before).after.output p = before.output p :=
  gunzip_keeps.frame input capacity [limit] before ⟨hi, hc, by simpa using hl⟩
    _ (by simp [Decoder.calls, Decoder.goOn, h, Answer.isMore]) written
    (by simp [h, Answer.written]) p hp

-- The work is bounded by the lengths of the input and of what may come out.
example (hi : input.length < 2 ^ 63) (hc : capacity < 2 ^ 63) (hl : limit < 2 ^ 64) :
    (gunzipDecoder.call true input capacity limit before).rounds ≤
      1024 * input.length + 4 * min limit capacity + 8192 :=
  gunzip_keeps.bounded input capacity [limit] before ⟨hi, hc, by simpa using hl⟩
    (limit, _) (by simp [Decoder.calls, Decoder.goOn])

-- The specification gives back what a simple encoder made, and how long the member was,
-- whatever follows it.
example (bytes rest : List UInt8) (h : bytes.length ≤ capacity) :
    gunzip capacity (gzipStored bytes ++ rest) = ⟨bytes.toArray, .ok (gzipStored bytes).length⟩ :=
  gunzip_gzipStored bytes rest capacity h

end GzipDecoder

/-! ## Loading a guest's kernel -/

section KernelLoad
open Odo.Spec.KernelLoad Odo.Refinement.KernelLoad
open Odo.Spec.KernelImage (Layout)

variable {ram : Region} {hash : List UInt64} {load : Nat → UInt64} {file : List UInt8}
  {initramfs tree : UInt64} {m : Memory} {l : Layout} {length : Nat}

-- What a caller may hand over: whole pages, whose end is an address, in one slice.
example (base : ram.base.toNat % 4096 = 0) (size : ram.size.toNat % 4096 = 0)
    (last : ram.base.toNat + ram.size.toNat < 2 ^ 64) (slice : ram.size.toNat < 2 ^ 63) :
    Real ram := ⟨base, size, last, slice⟩

-- What a file with the manifest's hash is, and what a kernel of a file is.
example : HasHash file hash ↔ file.length < 2 ^ 61 ∧
    (List.range 4).map (LeanSha256.Spec.digest file).word = hash := Iff.rfl
example {kernel : List UInt8} {room : Nat} (gzip : file.take 2 = [0x1f, 0x8b]) :
    IsKernelOf kernel file room ↔
      LeanGz.gunzip room file = ⟨kernel.toArray, .ok file.length⟩ := by
  simp [IsKernelOf, isGzip, gzip]
example {kernel : List UInt8} {room : Nat} (plain : file.take 2 ≠ [0x1f, 0x8b]) :
    IsKernelOf kernel file room ↔ kernel = file := by
  simp [IsKernelOf, isGzip, plain]

-- The steps accept what the specification accepts, and refuse the rest for its reason.
example (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    (run ram hash load file initramfs tree m).answer =
      match Spec.KernelLoad.load ram hash file initramfs.toNat tree.toNat with
      | .ok l => .ok (l.layout, l.kernel.length)
      | .error e => .error e := run_eq_spec real hload

-- 1 and 2.  An accepted file has the manifest's hash, RAM holds the kernel it is, and the
-- layout is what Linux's boot protocol asks for that kernel.
example (real : Real ram) (hload : LeanSha256.Spec.Loads load file)
    (h : (run ram hash load file initramfs tree m).answer = .ok (l, length)) :
    HasHash file hash ∧ ∃ kernel : List UInt8, kernel.length = length ∧
      IsKernelOf kernel file (ram.size.toNat - l.kernel) ∧
      (∀ p, p < length →
        (run ram hash load file initramfs tree m).after.ram (l.kernel + p) = kernel.getD p 0) ∧
      l.Good ram (headerOf kernel) length initramfs.toNat tree.toNat := right_bytes real hload h

-- 3.  Accepted or refused, only RAM from the kernel's address on changes, the decoder's
-- 3128 words and the 65,600 bytes for the kernel's first ones.
example (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    let after := (run ram hash load file initramfs tree m).after
    (∀ p, after.ram p ≠ m.ram p → ∃ l, early ram file initramfs.toNat tree.toNat = .ok l ∧
      l.kernel ≤ p ∧ p < ram.size.toNat) ∧
    (∀ i, 3128 ≤ i → after.work i = m.work i) ∧ ∀ p, 65600 ≤ p → after.peek p = m.peek p :=
  confined real hload

-- 4.  Around an accepted kernel, RAM is as it was.
example (real : Real ram) (hload : LeanSha256.Spec.Loads load file)
    (h : (run ram hash load file initramfs tree m).answer = .ok (l, length)) {p : Nat}
    (hp : p < l.kernel ∨ l.kernel + length ≤ p) :
    (run ram hash load file initramfs tree m).after.ram p = m.ram p := frame real hload h hp

-- 5.  Each of the two decodes is bounded.
example (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    let o := run ram hash load file initramfs tree m
    o.peekRounds ≤ 1024 * file.length + 4 * 64 + 8192 ∧
      o.unpackRounds ≤ 1024 * file.length + 4 * ram.size.toNat + 8192 := bounded real hload

-- No kernel that unpacks is refused for want of room for its first bytes, and none moves
-- when it is placed again.
example {room : Nat} {kernel : List UInt8} (h : unpack room file = .ok kernel)
    (hl : 64 ≤ kernel.length) : peek file = .ok (kernel.take 64) :=
  Refinement.KernelPeek.peek_agrees h hl
example (initramfs tree : Nat) :
    Spec.KernelLoad.load ram hash file initramfs tree ≠ .error .moved :=
  Refinement.KernelPeek.never_moved ram hash file initramfs tree

end KernelLoad

/-! ## Grants -/

section Grants
open Odo.Spec.Grant

variable {domains : List Allotment} {s : State}

-- After any calls by any domains, no two granted blocks share a byte.
example (h : start domains = .ok s) (reqs : List (Nat × Request)) {d e i j : Nat} {a b : Grant}
    (ha : (held (run s reqs) d)[i]? = some a) (hb : (held (run s reqs) e)[j]? = some b)
    (hne : d ≠ e ∨ i ≠ j) :
    a.block.offset + 2 ^ a.block.order ≤ b.block.offset ∨
      b.block.offset + 2 ^ b.block.order ≤ a.block.offset := grants_disjoint h reqs ha hb hne

-- Bytes, ids and slots are neither lost nor made.  Each block, divided or not, has one id
-- and one slot, and each split still to come has two set aside.
example (h : start domains = .ok s) (reqs : List (Nat × Request)) {d : Nat} {r : Reserve}
    (hr : (run s reqs)[d]? = some r) : ∃ a, domains[d]? = some a ∧
      (r.grants.map (2 ^ ·.block.order)).sum + (r.tree.free.map (2 ^ ·.order)).sum =
        (a.memory.roots.map (2 ^ ·.order)).sum ∧
      r.tree.blocks.length + (r.grants.map Grant.ids).sum + (r.pending.map Need.ids).sum +
        2 * r.splits + r.ids = a.ids ∧
      r.tree.blocks.length + (r.grants.map Grant.slots).sum + (r.pending.map Need.slots).sum +
        2 * r.splits + r.slots = a.slots :=
  reserve_conserved h reqs hr

-- What a call does and answers depends on its own domain's reserve alone.
example {s t : State} {d : Nat} (h : s[d]? = t[d]?) (req : Request) :
    (exec s d req).2 = (exec t d req).2 ∧ (exec s d req).1[d]? = (exec t d req).1[d]? ∧
      ∀ e, d ≠ e → (exec s d req).1[e]? = s[e]? := grantResult_local h req
example (s : State) (reqs : List (Nat × Request)) (d : Nat) :
    (run s reqs)[d]? = (run s (reqs.filter (·.1 = d)))[d]? := run_local s reqs d

-- A step the kernel refused, and a refused call, change nothing.
example (s : State) (d : Nat) (step : Step) : (exec s d (.abort step)).1 = s :=
  abort_unchanged s d step
example {d : Nat} {req : Request} {e : Refusal} (h : (exec s d req).2 = .refused e) :
    (exec s d req).1 = s := refused_unchanged h

-- The kernel is never asked for a split whose two halves have no id or slot left.
example {r : Reserve} (h : r.Invariant) {b : Cada.Block}
    (hs : (r.exec .next).2 = .step (.split b)) :
    r.tree.blocks.length + 2 + (r.grants.map Grant.ids).sum + (r.pending.map Need.ids).sum ≤
        r.allotment.ids ∧
      r.tree.blocks.length + 2 + (r.grants.map Grant.slots).sum + (r.pending.map Need.slots).sum ≤
        r.allotment.slots := Reserve.split_has_room h hs

-- An admitted demand is never refused later, and can be finished.
example {r : Reserve} (h : r.Invariant) (hp : r.pending ≠ []) :
    ∃ step, r.exec .next = (r, .step step) ∧ (r.exec (.commit step)).2 = .done :=
  Reserve.admitted_step h hp
example {r : Reserve} (h : r.Invariant) : ∃ steps : List Step,
    let r' := steps.foldl (fun r step => (r.exec (.commit step)).1) r
    r'.pending = [] ∧ r'.grants.map (fun g => (⟨g.block.order, g.ids, g.slots⟩ : Need)) =
      r.pending.reverse ++ r.grants.map (fun g => ⟨g.block.order, g.ids, g.slots⟩) :=
  Reserve.admitted_finishes h
example (h : start domains = .ok s) (reqs : List (Nat × Request)) :
    ∀ r ∈ run s reqs, r.Invariant := (run_invariant (start_spec h).1 reqs).1.each

-- Granted memory is granted again only after its revoke and then its reset.
example (h : start domains = .ok s) (before : List (Nat × Request)) {d : Nat} {g : Grant}
    (hg : g ∈ held (run s before) d) (hr : g.revoked = false) (reqs : List (Nat × Request))
    {e : Nat} {c : Cada.Block}
    (ht : (exec (run (run s before) reqs) e (.commit (.take c))).2 = .done)
    (hc : ¬ (c.offset + 2 ^ c.order ≤ g.block.offset ∨
      g.block.offset + 2 ^ g.block.order ≤ c.offset)) :
    ∃ a b z, reqs = a ++ (d, .commit (.revoke g.block)) :: b ++
        (d, .commit (.reset g.block)) :: z ∧
      (exec (run (run s before) a) d (.commit (.revoke g.block))).2 = .done ∧
      (exec (run (run s before) (a ++ (d, .commit (.revoke g.block)) :: b)) d
        (.commit (.reset g.block))).2 = .done := regrant_after_reset h before hg hr reqs ht hc

-- Returning everything restores the reserve the domain started with, whole.
example (h : start domains = .ok s) (reqs : List (Nat × Request)) {d : Nat} {first r : Reserve}
    (hf : s[d]? = some first) (hr : (run s reqs)[d]? = some r) :
    (run s (reqs ++ r.returnAll.map (d, ·)))[d]? = some first := returnAll_restores h reqs hf hr

-- A demand is refused only when it has to be, also when blocks are already granted.
example {r : Reserve} (h : r.Invariant) (hp : r.pending = []) (needs : List Need) :
    (∃ r', r.ask needs = .ok r') ↔
      (needs.map Need.ids).sum +
        2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.ids ∧
      (needs.map Need.slots).sum +
        2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.slots ∧
      (∀ n ∈ needs, r.tree.minOrder ≤ n.order) ∧
      ∃ blocks : List Cada.Block, blocks.map (·.order) = needs.map (·.order) ∧
        blocks.Pairwise Cada.Block.Disjoint ∧ ∀ b ∈ blocks, r.tree.Available b :=
  Reserve.ask_accepts_iff h hp needs

-- That is the exact number of splits when `tidy` has no merge to name.
example {r : Reserve} (h : r.Invariant) (hp : r.pending = [])
    (ht : r.tidy = .error .nothingToMerge) (needs : List Need) :
    (∃ r', r.ask needs = .ok r') ↔
      ∃ n, Cada.BlockTree.splits r.tree (demands needs) = .ok n ∧
        (needs.map Need.ids).sum + 2 * n ≤ r.ids ∧ (needs.map Need.slots).sum + 2 * n ≤ r.slots :=
  Reserve.ask_accepts_iff_tidy h hp ht needs

-- With nothing granted, that is a count of bytes.
example {r : Reserve} (h : r.Invariant) (hg : r.grants = []) (hp : r.pending = [])
    (needs : List Need) : (∃ r', r.ask needs = .ok r') ↔
      r.tree.blocks.length + (needs.map Need.ids).sum +
        2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.allotment.ids ∧
      r.tree.blocks.length + (needs.map Need.slots).sum +
        2 * Cada.BlockTree.mostSplits r.tree (demands needs) ≤ r.allotment.slots ∧
      (∀ n ∈ needs, r.allotment.memory.minOrder ≤ n.order) ∧
      ∀ k, ((needs.filter (k ≤ ·.order)).map (2 ^ ·.order)).sum ≤
        ((r.allotment.memory.roots.filter (k ≤ ·.order)).map (2 ^ ·.order)).sum :=
  Reserve.ask_accepts_iff_counted h hg hp needs

-- Cada's compiled block tree can hold the memory of every domain.
example (h : start domains = .ok s) (reqs : List (Nat × Request)) {d : Nat} {r : Reserve}
    (hr : (run s reqs)[d]? = some r) {smallest count words : UInt64}
    (memory : Cada.Core.BlockTree.Roots words)
    (hstart : (Cada.Core.BlockTree.start smallest count words memory).read 0 = 0)
    (hconfig : Cada.Core.BlockTree.configIn memory.mem smallest count = r.allotment.memory) :
    ∃ (p : Cada.Core.BlockTree.BlockTree) (calls : List Cada.Core.BlockTree.Call),
      p.mem = Cada.Core.BlockTree.start smallest count words memory ∧
      (calls.foldl Cada.Core.BlockTree.Call.run p).state = r.tree :=
  Refinement.Grant.tree_runs h reqs hr memory hstart hconfig

end Grants

/-! ## Grants in the kernel's terms -/

section GrantedUntypeds
open Odo.Spec.Grant Odo.System
open Cada.Core.BlockTree (Call Roots configIn)
open SeLe4n.Model (UntypedObject)

variable {domains : List Allotment} {s : State}

example (u : UntypedObject) (b : Cada.Block) : Covers u b ↔
    u.regionBase.val = b.offset ∧ u.regionSize = 2 ^ b.order :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

-- Untypeds that cover two granted blocks have disjoint regions, whoever holds them.
example (h : start domains = .ok s) (reqs : List (Nat × Request)) {d e i j : Nat} {a b : Grant}
    (ha : (held (run s reqs) d)[i]? = some a) (hb : (held (run s reqs) e)[j]? = some b)
    (hne : d ≠ e ∨ i ≠ j) {u v : UntypedObject} (hu : Covers u a.block) (hv : Covers v b.block) :
    u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val :=
  grantedUntypeds_disjoint h reqs ha hb hne hu hv

-- So have those that cover blocks of one compiled tree, or of two domains' trees.
example {words smallest count : UInt64} {memory : Roots words} {calls : List Call}
    {tree : Cada.Core.BlockTree.BlockTree} (h : Running smallest count memory calls tree)
    {i j : Nat} {a b : Cada.Block} (ha : tree.state.live[i]? = some a)
    (hb : tree.state.live[j]? = some b) (hne : i ≠ j) {u v : UntypedObject} (hu : Covers u a)
    (hv : Covers v b) : u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val :=
  treeUntypeds_disjoint h ha hb hne hu hv
example (h : start domains = .ok s) {d e : Nat} (hne : d ≠ e) {x y : Allotment}
    (hx : domains[d]? = some x) (hy : domains[e]? = some y)
    {words₁ smallest₁ count₁ : UInt64} {memory₁ : Roots words₁} {calls₁ : List Call}
    {tree₁ : Cada.Core.BlockTree.BlockTree} (h₁ : Running smallest₁ count₁ memory₁ calls₁ tree₁)
    (c₁ : configIn memory₁.mem smallest₁ count₁ = x.memory)
    {words₂ smallest₂ count₂ : UInt64} {memory₂ : Roots words₂} {calls₂ : List Call}
    {tree₂ : Cada.Core.BlockTree.BlockTree} (h₂ : Running smallest₂ count₂ memory₂ calls₂ tree₂)
    (c₂ : configIn memory₂.mem smallest₂ count₂ = y.memory) {a b : Cada.Block}
    (ha : a ∈ tree₁.state.live) (hb : b ∈ tree₂.state.live) {u v : UntypedObject}
    (hu : Covers u a) (hv : Covers v b) : u.regionBase.val + u.regionSize ≤ v.regionBase.val ∨
      v.regionBase.val + v.regionSize ≤ u.regionBase.val :=
  runningUntypeds_disjoint h hne hx hy h₁ c₁ h₂ c₂ ha hb hu hv

end GrantedUntypeds

section Windows

open Odo.Spec.Windows

-- Every pixel is drawn by one: the bar, the first window that covers it, or the ground.
example (windows : List Window) (x y : Nat) : ∃ o, Draws windows x y o ∧
    ∀ other, Draws windows x y other → other = o :=
  ⟨_, (pixel_has_one_owner windows x y _).mpr rfl, fun _ h => (pixel_has_one_owner _ _ _ _).mp h⟩
example (windows : List Window) (x y machine column line : Nat) :
    Draws windows x y (.picture machine column line) ↔ 24 ≤ y ∧ ∃ front w behind,
      windows = front ++ w :: behind ∧
      (∀ f ∈ front, ¬ ((f.place.x ≤ x + 4 ∧ x < f.place.x + f.place.width + 4) ∧
        f.place.y ≤ y + 20 ∧ y < f.place.y + f.place.height + 4)) ∧
      w.machine = machine ∧ ((w.place.x ≤ x ∧ x < w.place.x + w.place.width) ∧
        w.place.y ≤ y ∧ y < w.place.y + w.place.height) ∧
      x = w.place.x + column ∧ y = w.place.y + line := Iff.rfl
-- No machine draws in the bar, a frame or a window in front of its own.
example {windows : List Window} {x y machine column line : Nat}
    (h : owner windows x y = .picture machine column line) :
    24 ≤ y ∧ ∃ front w behind, windows = front ++ w :: behind ∧
      (∀ f ∈ front, ¬ f.place.Covers x y) ∧ w.machine = machine ∧ w.place.Shows x y ∧
      column < w.place.width ∧ line < w.place.height := frame_is_ours h
-- A window that is opened, moved or raised is wholly on the screen, and the one in front is
-- seen whole.
example {d : Desk} (h : d.Kept) (machine x y width height : Nat) :
    (d.open machine x y width height).Kept ∧ (d.move machine x y width height).Kept ∧
      (d.raise machine).Kept ∧ (d.close machine).Kept :=
  ⟨h.open .., h.move .., h.raise _, h.close _⟩
example {s : Screen} {w : Window} (rest : List Window) (hf : w.place.Fits s) {x y : Nat}
    (h : w.place.Covers x y) : x < s.width ∧ y < s.height ∧ owner (w :: rest) x y =
      if w.place.Shows x y then .picture w.machine (x - w.place.x) (y - w.place.y)
      else .frame w.machine := front_is_whole rest hf h
-- The linked loop names the owner, and is right up to the column it gives.
example {width x y : UInt64} (hw : width.toNat ≤ 4096) (hx : x.toNat < width.toNat)
    (hy : y.toNat < 4096) {windows : List Window} {places : List UInt64}
    (hp : places.map UInt64.toNat = windows.map (Refinement.Windows.number ·.place))
    (hs : ∀ w ∈ windows, Refinement.Windows.Small w.place) :
    let found := Refinement.Windows.ask width x y places
    let last := found.1.toNat % 2 ^ 16
    Refinement.Windows.named windows found = owner windows x.toNat y.toNat ∧ x.toNat < last ∧
      last ≤ width.toNat ∧ (last = width.toNat ∨ last ∈ Refinement.Windows.ends windows) ∧
      ∀ n, x.toNat + n < last → owner windows (x.toNat + n) y.toNat =
        (owner windows x.toNat y.toNat).right n := Refinement.Windows.ask_correct hw hx hy hp hs

end Windows

section Display

open Odo.Spec.Display
open Odo.Spec.VirtioGpu (Command Queue Rectangle Format word)

-- Whatever a guest asks for, what is copied comes from memory that it attached to a picture and
-- goes to that picture's bytes in its own slot, and is no more than the slot holds.
example {d : Device} (k : d.Kept) {queue : Queue} {bytes : List UInt8}
    {pieces : Option (List Nat)} {slot : Nat} {moves : List Move}
    (h : (d.take queue bytes pieces).copied = some (slot, moves)) :
    slot < d.limits.slots ∧ ∃ p, d.slots[slot]? = some (some p) ∧
      p.width * 4 * p.height ≤ d.limits.room ∧ moves.length ≤ p.width * 4 * p.height ∧
      ∀ m ∈ moves, (∃ length, p.pieces[m.piece]? = some length ∧ m.from < length) ∧
        m.to < p.width * 4 * p.height := copy_in_bounds k h
example (limits : Limits) : (Device.new limits).Kept := kept_new limits
example {d : Device} (k : d.Kept) (queue : Queue) (bytes : List UInt8)
    (pieces : Option (List Nat)) (hp : ∀ number count l,
      Odo.Spec.VirtioGpu.parse queue bytes = .ok (.attach number count) → pieces = some l →
        l.length = count) :
    (d.take queue bytes pieces).device.Kept := k.take queue bytes pieces hp
-- A copy leaves no byte of the part out.
example {p : Picture} {part : Rectangle} {offset : Nat}
    (h : p.sourceEnd part offset ≤ p.pieces.sum) :
    (p.moves part offset).length = part.height * (part.width * 4) := length_moves h
-- Only a guest's own pictures keep it from making another that fits.
example {d : Device} (number : Nat) (format : Format) (width height : Nat)
    (pieces : Option (List Nat)) :
    (d.run (.create number format width height) pieces).answer = .done ↔
      (∀ p, some p ∈ d.slots → p.number ≠ number) ∧ width * 4 * height ≤ d.limits.room ∧
        none ∈ d.slots := create_iff number format width height pieces
example (d : Device) (c : Command) (pieces : Option (List Nat)) :
    (d.run c pieces).device.limits = d.limits := limits_stay d c pieces
-- The linked code reads a command as the specification does.
example (queue : Queue) (bytes : List UInt8) (hl : bytes.length < 2 ^ 64) {kind a b c d : UInt64}
    (hk : Refinement.Display.Holds kind (word bytes 0) (word bytes 1))
    (ha : Refinement.Display.Holds a (word bytes 6) (word bytes 7))
    (hb : Refinement.Display.Holds b (word bytes 8) (word bytes 9))
    (hc : Refinement.Display.Holds c (word bytes 10) (word bytes 11))
    (hd : Refinement.Display.Holds d (word bytes 12) (word bytes 13)) :
    Refinement.Display.meaning (Core.Display.command (Refinement.Display.queueWord queue)
        (.ofNat bytes.length) kind a b c d) a b c d =
      (Odo.Spec.VirtioGpu.parse queue bytes).mapError (·.code) :=
  Refinement.Display.command_correct queue bytes hl hk ha hb hc hd
-- Its loop copies the bytes that the specification names, in a round for each line and piece.
example {p : Picture} {part : Rectangle} {size corner extent offset : UInt64}
    {pieces : List UInt64} (h : Refinement.Display.Words p part size corner extent)
    (hs : p.size < 2 ^ 64) (hh : p.Has part) (hx : 0 < part.width) (hy : 0 < part.height)
    (hp : pieces.map UInt64.toNat = p.pieces) (ht : p.pieces.sum < 2 ^ 64) :
    (Refinement.Display.copy (part.height + pieces.length) size corner extent offset pieces).map
        (·.flatMap Refinement.Display.Run.moves) =
      if p.sourceEnd part offset.toNat ≤ p.pieces.sum then some (p.moves part offset.toNat)
      else none := Refinement.Display.copy_correct h hs hh hx hy hp ht
example {rounds : Nat} {size corner extent offset : UInt64} {pieces : List UInt64}
    {runs : List Refinement.Display.Run}
    (h : Refinement.Display.copy rounds size corner extent offset pieces = some runs) :
    runs.length ≤ rounds := Refinement.Display.copy_rounds h

end Display

section Focus

open Odo.Spec.Focus
open Odo.Spec.VirtioInput (Event)

-- Nobody but the listener is told anything.
example (s : Seat) (e : Event) (listener : Listener) :
    (∀ said ∈ (s.take e).2, said.to = s.focus) ∧
      ∀ said ∈ (s.turnTo listener).2, said.to = s.focus := event_reaches_focus_only s e listener
-- The chord's last key is told to nobody, and Odo has the focus.
example {s : Seat} (h : s.down chordKey = false) (hc : s.down.chord = true) :
    (s.take (.key chordKey true)).1.focus = none ∧
      ∀ said ∈ (s.take (.key chordKey true)).2, said.event ≠ .key chordKey true :=
  chord_reaches_nobody h hc
-- After any run from the start, whoever does not have the focus believes that no key is held.
example (steps : List Step) (listener : Listener) (h : (Seat.new.run steps).1.focus ≠ listener) :
    nothing.hears (saidTo listener (Seat.new.run steps).2) = nothing :=
  focus_change_releases steps listener h
-- And everyone believes what the seat keeps for them, which is only what is held.
example {s : Seat} (k : s.Kept) (steps : List Step) (listener : Listener) :
    (s.belief listener).hears (saidTo listener (s.run steps).2) =
      (s.run steps).1.belief listener := believed k steps listener
example {s : Seat} (k : s.Kept) (step : Step) : (s.step step).1.Kept := k.step step
example : Seat.new.Kept := kept_new
example {s : Seat} (k : s.Kept) (h : s.down = nothing) (listener : Listener) :
    s.belief listener = nothing := all_up k h listener
-- Whoever lost some events can be told what holds.
example {before now : Held} (hb : before.Small) (hn : now.Small) :
    before.hears (settle before now) = now := settle_settles hb hn
-- The linked code answers for a key as the specification's step does, and its loop says `settle`.
example (code down held told first second : UInt64) :
    (Core.Focus.key code down held told first second).toNat =
      if down = 0 then (Refinement.Focus.has told (code.toNat % 64)).toNat
      else if !exists? code.toNat || Refinement.Focus.has held (code.toNat % 64) then 0
      else if code.toNat = chordKey &&
        ((Refinement.Focus.has first 29 || Refinement.Focus.has second 33) &&
          (Refinement.Focus.has first 56 || Refinement.Focus.has second 36)) then 2 else 1 :=
  Refinement.Focus.key_correct code down held told first second
example {words : List UInt64} {h : Held} (k : Refinement.Focus.Keeps words h) {code : UInt64}
    (hc : code.toNat < codes) (down : UInt64) :
    Refinement.Focus.Keeps (words.set (code.toNat / 64) (Core.Focus.mark code down
      (words.getD (code.toNat / 64) 0))) (h.with code.toNat (down != 0)) := k.mark hc down
example {before now : List UInt64} {b n : Held} (hb : Refinement.Focus.Keeps before b)
    (hn : Refinement.Focus.Keeps now n) : Refinement.Focus.say before now = settle b n :=
  Refinement.Focus.say_correct hb hn

end Focus

section Multiplexer

open Odo.Spec.Multiplexer

-- A byte that is typed is heard by the chosen machine or by none, and the way back by none.
example {s : Screen} {machines stream : Nat} {b : UInt8} (h : (s.type machines b).2.1 = some stream) :
    stream = s.focus ∧ stream ≠ 0 ∧ b ≠ 29 := typed_reaches_chosen_only h
example (s : Screen) (machines : Nat) :
    (s.type machines 29).2.1 = none ∧ (s.type machines 29).1.focus = 0 := back_reaches_nobody s machines
-- What the machines write changes nothing about who hears what.
example (machines : Nat) (steps : List Step) (s t : Screen) (h : s.focus = t.focus) :
    (s.run machines steps).2.1 = (t.run machines (steps.filter (·.isTyped))).2.1 :=
  heard_whatever_is_written machines steps s t h
-- The terminal is sent printable ASCII and the ends of rows, whatever the machines write.
example (machines : Nat) {steps : List Step} (known : ∀ w b, Step.write w b ∈ steps → w < 10) :
    ∀ b ∈ (Screen.new.run machines steps).2.2,
      (32 ≤ b.toNat ∧ b.toNat ≤ 126) ∨ b = 13 ∨ b = 10 := sent_safe machines known
-- It is rows, and the beginning of at most one more.  Each names the stream that said it, in one piece, and fits.
example (machines : Nat) {steps : List Step} (known : ∀ w b, Step.write w b ∈ steps → w < 10) :
    ∃ (lines : List Line) (last : List Line),
      (Screen.new.run machines steps).2.2 =
        lines.flatMap (fun l => mark l.stream l.goesOn ++ l.text ++ [13, 10]) ++
          last.flatMap (fun l => mark l.stream l.goesOn ++ l.text) ∧
      last.length ≤ 1 ∧ ∀ l ∈ lines ++ last,
        l.stream < 10 ∧ l.text.length ≤ 76 ∧ l.text <:+: shownOf .plain (wrote l.stream steps) := by
  obtain ⟨lines, last, h, one, right⟩ := sent_rows machines known
  exact ⟨lines, last, h, one, fun l hl => ⟨(right l hl).stream, (right l hl).short, (right l hl).own⟩⟩
example (stream : Nat) (goesOn : Bool) :
    mark stream goesOn = [.ofNat (48 + stream), if goesOn then 43 else 124, 32] := rfl
example {s : Screen} {stream : Nat} (h0 : s.focus ≠ 0) (h1 : stream ≠ s.focus) (h2 : stream ≠ 0)
    (b : UInt8) : (s.write stream b).2 = [] := others_are_silent h0 h1 h2 b
-- The linked code answers as the specification's steps do.
example (e : Escape) (b : UInt8) :
    Core.Multiplexer.clean (Refinement.Multiplexer.escapeWord e) b.toUInt64 =
      Refinement.Multiplexer.escapeWord (clean e b).1 ||| Refinement.Multiplexer.shownWord (clean e b).2 :=
  Refinement.Multiplexer.clean_correct e b
example (focus stream : UInt64) :
    Core.Multiplexer.place focus stream =
      Refinement.Multiplexer.placeWord (place focus.toNat stream.toNat) :=
  Refinement.Multiplexer.place_correct focus stream
example (focus machines : UInt64) (b : UInt8) (hf : focus.toNat < 10) :
    (Core.Multiplexer.hear focus machines b.toUInt64).toNat =
      (hear focus.toNat machines.toNat b).1 + 256 * ((hear focus.toNat machines.toNat b).2.getD 0) :=
  Refinement.Multiplexer.hear_correct focus machines b hf

end Multiplexer

section Switch

open Odo.Spec.Switch

-- A frame goes only where frames may flow, never back, and only under its sender's address.
example {s : Switch} {i j destination source : Nat} (h : j ∈ s.receivers i destination source) :
    s.flows i j = true ∧ j ≠ i := forward_respects_flows h
example {s : Switch} {i j destination source : Nat} (h : j ∈ s.receivers i destination source) :
    s.addresses[i]? = some source := source_is_the_senders h
-- One for a single machine reaches that one alone.
example {s : Switch} {i j destination source : Nat} (single : isGroup destination = false)
    (h : j ∈ s.receivers i destination source) : s.addresses[j]? = some destination :=
  only_the_addressee single h
example {s : Switch} (v : s.Valid) {i destination source : Nat}
    (single : isGroup destination = false) {j k : Nat} (hj : j ∈ s.receivers i destination source)
    (hk : k ∈ s.receivers i destination source) : j = k := at_most_one v single hj hk
-- And an honest frame arrives.
example {s : Switch} {i j destination source address : Nat} (other : i ≠ j)
    (flow : s.flows i j = true) (honest : s.addresses[i]? = some source)
    (there : s.addresses[j]? = some address)
    (meant : isGroup destination = true ∨ destination = address) :
    j ∈ s.receivers i destination source := reaches other flow honest there meant
-- After any run, a port has what it would have if only those had sent from whom frames may flow.
example (s : Switch) (room j : Nat) (waiting : Waiting) (steps : List Step) :
    s.run room waiting steps j = s.run room waiting (steps.filter (s.concerns j)) j :=
  heard_from_flows_only s room j waiting steps
example {s : Switch} {room : Nat} {waiting : Waiting} (h : ∀ j, (waiting j).length ≤ room)
    (steps : List Step) (j : Nat) : (s.run room waiting steps j).length ≤ room :=
  waiting_bounded h steps j
example {s : Switch} {room : Nat} {waiting : Waiting} {steps : List Step} {j : Nat} {frame : Frame}
    (h : frame ∈ s.run room waiting steps j) :
    frame ∈ waiting j ∨ ∃ i, .send i frame ∈ steps ∧ s.flows i j = true ∧
      s.addresses[i]? = some frame.source := heard_was_sent h
-- The switch that a manifest permits never sends against its labels.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {ports : List Port}
    {i j destination source : Nat}
    (h : j ∈ (ofDomains m.domains ports).receivers i destination source) :
    ∃ a b c d, ports[i]? = some a ∧ ports[j]? = some b ∧ m.domains[a.domain]? = some c ∧
      m.domains[b.domain]? = some d ∧ Spec.Manifest.flowsTo c.label d.label = true :=
  forward_respects_labels w h
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) : (ofManifest m).Valid :=
  ofManifest_valid w
-- The linked code answers as the specification does.
example {s : Switch} {flows i j own address destination source : UInt64}
    (hj : j.toNat < 64) (hf : flows.toNat.testBit j.toNat = s.flows i.toNat j.toNat)
    (hi : s.addresses[i.toNat]? = some own.toNat)
    (ha : s.addresses[j.toNat]? = some address.toNat) :
    Core.Switch.delivers flows i j own address destination source =
      if s.delivers i.toNat j.toNat destination.toNat source.toNat then 1 else 0 :=
  Refinement.Switch.delivers_correct hj hf hi ha

end Switch

section Socket

open Odo.Spec.Socket Odo.Spec.VirtioDevice

variable {reach : Nat → Bool} {own readable writable piece receiver : Nat} {bytes header : List UInt8}

-- Whoever gets something because of a packet is reached by its sender, or is the sender itself.
example (h : delivered reach own bytes readable writable piece = some (receiver, header)) :
    reach receiver = true ∨ receiver = own := delivered_respects_reach h
-- What it gets is a whole header that names it, and says who sent it.
example (ho : own < 2 ^ 32)
    (h : delivered reach own bytes readable writable piece = some (receiver, header)) :
    header.length = 44 ∧ number header 8 8 = receiver + 3 ∧
      (receiver ≠ own → number header 0 8 = own + 3) := source_is_the_senders ho h
example (h : action reach own bytes readable writable = .pass receiver) :
    reach receiver = true ∧ number bytes 0 8 = own + 3 ∧ number bytes 8 8 = receiver + 3 ∧
      number bytes 24 4 ≤ readable - 44 ∧ (number bytes 24 4 ≠ 0 → number bytes 30 2 = 5) :=
  pass_sound h
-- A connection that the manifest does not permit is refused, and no reset follows another.
example {p : SocketHeader} (hp : parseSocket (own + 3) bytes = .ok p) (hr : p.operation = .request)
    (hl : p.length = 0) (h : 3 ≤ p.destination → reach (p.destination - 3) = false) :
    delivered reach own bytes readable 0 piece = some (own, answered own bytes) :=
  refused_at_once hp hr hl h
example (ht : number bytes 28 2 = 1) (h : number bytes 30 2 = 3) :
    action reach own bytes readable writable ≠ .reset := reset_unanswered ht h
-- The data arrives in order and once, and all of it if there is room.
example (data : List UInt8) (rooms : List Nat) : (carry data rooms).flatten <+: data :=
  carry_prefix data rooms
example (data : List UInt8) (rooms : List Nat) (h : ∀ r ∈ rooms, 44 < r)
    (enough : data.length ≤ rooms.length) (some : rooms ≠ []) :
    (carry data rooms).flatten = data := carry_whole data rooms h enough some
-- Sockets join only machines that have them and whose labels let each tell the other anything.
example {m : Spec.Manifest.Manifest} (w : m.WellFormed) {i j : Nat} (h : reachOf m i j = true) :
    i ≠ j ∧ ∃ a b c d, m.machines[i]? = some a ∧ m.machines[j]? = some b ∧
      a.sockets = true ∧ b.sockets = true ∧
      m.domains[(m.domainOf a.monitor.toNat).toNat]? = some c ∧
      m.domains[(m.domainOf b.monitor.toNat).toNat]? = some d ∧
      Spec.Manifest.flowsTo c.label d.label = true ∧
      Spec.Manifest.flowsTo d.label c.label = true := reach_respects_labels w h
example (m : Spec.Manifest.Manifest) (i j : Nat) : reachOf m i j = reachOf m j i :=
  reach_both m i j
example {i j : Nat} (h : address i = address j) : i = j := address_injective h
-- The linked code answers as the specification does.
example {own set source destination kind readable writable : UInt64}
    (hr : ∀ j, set.toNat.testBit j = reach j) (ho : own.toNat < 2 ^ 32)
    (length : bytes.length = min 44 readable.toNat) (h0 : source.toNat = number bytes 0 8)
    (h1 : destination.toNat = number bytes 8 8) (h3 : kind.toNat = number bytes 24 8) :
    Refinement.Socket.meaning
        (Core.Socket.judge own set source destination kind readable writable) =
      action reach own.toNat bytes readable.toNat writable.toNat :=
  Refinement.Socket.judge_eq_spec hr ho length h0 h1 h3
example {own reset piece source destination ports kind flags taken : UInt64}
    (ho : own.toNat < 2 ^ 32) (hp : piece.toNat < 2 ^ 32)
    (h0 : source.toNat = number bytes 0 8) (h1 : destination.toNat = number bytes 8 8)
    (h2 : ports.toNat = number bytes 16 8) (h3 : kind.toNat = number bytes 24 8)
    (h4 : flags.toNat = number bytes 32 8) (h5 : taken.toNat = number bytes 40 4) :
    Refinement.Socket.header
        (Core.Socket.word · own reset piece source destination ports kind flags taken) =
      if reset = 1 then answered own.toNat bytes else passed bytes piece.toNat :=
  Refinement.Socket.word_eq_spec ho hp h0 h1 h2 h3 h4 h5
example (left writable : UInt64) (h : left.toNat < 2 ^ 32) :
    (Core.Socket.piece left writable).toNat =
      match Spec.Socket.piece left.toNat writable.toNat with
      | none => 0
      | some n => n + 1 := Refinement.Socket.piece_eq_spec left writable h

end Socket
