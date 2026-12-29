# Threat model

## Assets

1. Each guest's memory, register state and device state.
2. The monitor's own integrity and availability.
3. Isolation between guests, and between guests and other seLe4n components.

## Adversaries

Each is answered by a theorem of the WS-VM plan (§5.2, T1 to T8) or by a gate.
A theorem not yet proved is a gap, and names the phase that closes it; until
the kernel can run a guest (`REGISTERED_DEBT.md`, *Kernel virtualization
support*) no isolation claim is made.

| Adversary | Controls | Answered by | Today |
|---|---|---|---|
| **A malicious guest** (the primary one) | All its EL1/EL0 software: every exit reason, faulting address, instruction encoding, MMIO value, virtqueue descriptor and interrupt pattern.  It may try to escape, read another guest's data, or exhaust the monitor | T3 (cores refine their specifications and stay in bounds), T4 (work bounded by configuration), T2 (a guest step is confined) | Specification of the guest memory map (`Disjoint.address_unique`) and ten proved cores of the monitor: they read an exit (`exit_eq_spec`, `decode_eq_spec`), resolve a memory access (`access_eq_spec`), answer a trapped register (`classify_eq_spec`), keep its interrupts' state and choose what to deliver (`distributor_eq_spec`, `delivery_eq_spec`), keep its physical timer (`timer_eq_spec`), answer a virtio device's registers (`transport_eq_spec`), walk its queues in memory the guest may rewrite meanwhile (`walk_eq_spec`, `walk_bounded`) and hand back an exception (`syndrome_eq_spec`).  T3 and T4 close per core in VM11 to VM16, T2 in VM9 |
| **A compromised monitor** | Every capability of its one VM | T5 (authority confined to the manifest's row), T6 (VM isolation) | Gap: VM11 (T5), VM20 (T6) |
| **A compromised backend or driver** | Its device, and one channel per client VM | D10 (it sees only a restricted pool), T5.  In a guest with a common pool (D27) it sees what every device of that guest shares, and the little ordinary memory that Linux may put there; for a bus-mastering device, D12 | Gap: VM11, VM15; D12 waits for the hardware experiment VM4.9 |
| **A hostile peer VM** | Itself, and any channel the manifest declares | T2, T6, and T7 for time | Gap: VM9, VM20.  Cache timing between domains stays a documented channel (*Side channels between guests*) |
| **A malformed manifest** | Every byte the validator reads | The validator accepts exactly the well-formed manifests and is total on arbitrary bytes | `validate_iff_wellFormed`, and 9,741 manifests replayed.  Gap: VM11.7, no initialiser reads one yet.  A manifest that misnames a bus master is not caught (*Which devices master the bus*) |
| **A malformed or altered guest kernel** | Every byte of the kernel's file, plain or gzip | The file is hashed before anything else is read from it; a file with the right hash is still untrusted input: it can change only its own guest's RAM and the loader's work area, in bounded work | `right_bytes`, `confined`, `bounded`, and 229 files replayed.  Gap: VM18.4, no component loads a kernel yet |
| **A guest's own firmware or disk** | Everything in the guest that boots from them | They are a guest's code, and the first row covers them: lean-boot (D24) is no part of Odo and no theorem rests on it.  T8 measures the firmware's image and not what it then reads from the disk, nor its variables.  The variables say what the guest boots next, and the guest may change them, as it may its own disk; no other guest can (`others_keep`).  What serves its other devices cannot reach the pool of the variables' disk (`variables_there`, `common_there`) | The pin and its gate, `check_guest_firmware.py`, and `run_distribution.py`.  Gap: VM16.16, no component serves the disk yet |
| **A VM on the shared screen** | Its own pictures and drawing commands.  It may try to draw over another VM or a frame, read another's window, or hear keys that are not for it | D28's cores: `pixel_has_one_owner`, `frame_is_ours`, `copy_in_bounds`, `event_reaches_focus_only` | `odo-screen` and `odo-input` carry the bytes, `odo-compositor` draws and `odo-seat` chooses who hears; they have run on the test bench alone (D31), with two Linux guests.  Gap: VM16.22 to VM16.25.  A false frame inside its own window is possible; the bar outside it is what to believe |
| **A VM on the network between guests** | Every frame it sends: its addresses, its length, how many.  It may try to reach a VM that it may not, speak as another, fill what others need, or signal back where only one direction is permitted | `forward_respects_labels`, `source_is_the_senders`, `heard_from_flows_only`, `waiting_bounded` | `odo-switch` and `odo-network`, which have run on the test bench alone (D31), with two Linux guests.  A VM can still flood one that it may send to, whose frames from others are then lost.  Where the switch serves everyone in turn, how long that takes is a timing channel (T7).  Gap: VM16.8, VM16.9, VM17.7 |
| **A VM on a disk that others share** | Every request it makes: its kind, sector and length, and how many.  It may try to read or change what another VM keeps there, to change a system that several start from, or to leave something in it for its next life | `clientSector_in_extent`, `others_keep`, `shared_keeps`, `start_fresh` | `odo-disk` over `odo-core-extent`, which has run on the test bench alone (D31), with two Linux guests.  No request moves more than 4 MB, and no turn twice as much (`action_limited`, and `odo-disk` by its tests), so a VM that asks without end leaves the others their turns.  All VMs on a disk and the program that serves it have one label, so this keeps apart VMs that the kernel would let talk.  A VM learns from the time its requests take how busy the disk is.  What a VM wrote to a system stays on the real disk, where no VM can read it, until its next life writes there.  Gap: VM16.6 |
| **A VM with sockets to others** | Every packet it sends: its addresses, its kind and length, how many, and whether it takes what others send.  It may try to reach a VM that it may not, or speak as another | `delivered_respects_reach`, `source_is_the_senders`, `reach_respects_labels`, `refused_at_once` | `odo-socket` over `odo-core-socket`, which has run on the test bench alone (D31), with two Linux guests.  A VM that takes nothing holds up all that its peers send by socket, to others too, for a limited time once; then they are told that the connection is gone.  The relay sees the sockets' pool of every VM that it serves and no other memory of theirs.  Gap: VM16.10 |
| **A VM that keeps ending** | When and how it ends, and how often.  It may try to keep the machine busy with its restarts, or to find what was in memory before it | `restarts_bounded`: it is started again no more often than its allowance permits; `ended_stops`, `stopped_stays` | `odo-core-lifecycle`, which has run on the test bench alone (D31), where a small guest and Linux are started again.  That its memory is cleared first is by test.  Gap: VM18.5, VM18.7; the manifest does not say how often yet |
| **A VM and its watchdog** | When it switches it on, pets it, and what it writes to its registers | `unpetted`, `petted_quiet` | It can only have itself ended, as it can with a power call.  A VM that hangs without having switched it on is not noticed: its watchdog is an offer to it and no check on it |
| **A VM that wants all the random numbers** | How often and how much it asks | `run_bounded`: it gets its allowance and no more; no byte is given twice | `odo-entropy`, which Linux drives on the test bench, where its reads come no faster than the allowance.  That the allowances together are no more than the hardware makes is not checked yet.  Gap: VM16.4, which gives each guest a generator of its own, so that none can empty the hardware for the others |
| **A random number generator that is broken, or was made to be** | Every word that it gives, and all that it says of itself | No guest gets its words and none is used as a key: at least two sources are mixed by the proved SHA-256, the chip counts for at most 1 bit in 32 until it is measured, and nothing goes out before a full seed of 256 bits.  If one source is good, the mix is | Gap: VM16.4.  No proof says that a number is random |
| **A VM that prints to a person's terminal** | Every byte of its console's output, orders to the terminal among them | `sent_safe`: only printable ASCII and the ends of rows reach the terminal; `sent_rows`: each row says whose it is; `typed_reaches_chosen_only`, `back_reaches_nobody`, `heard_whatever_is_written`: no guest hears what is typed for another, or keeps a person from leaving | `odo-console` over `odo-core-multiplexer`, which has run on the test bench alone (D31), where a guest attacks the terminal.  After its own digit a guest can write what it likes, so the digit is what to believe.  It learns from the time that its text takes how busy the terminal is.  Gap: VM16.1, the program that holds the port on seLe4n |
| **A hostile USB device** | Every descriptor and report, and what it claims to be, a disk that is also a keyboard among them | A native driver with a proved parser; a keyboard plugged in later is used only once the user accepts it | Gap: VM17.8, VM17.9 |
| **A hostile disk** | Every block it returns, its size and its silence.  An NVMe disk is its own bus master, so it can also read and write whatever its way to memory lets it.  An SD card and a USB disk reach no memory by themselves | Memory: odo-drive's theorems for what a driver asks for, and for an NVMe disk the windows of its bridge (`OdoDrive.Bridge.plan_keeps`) or, on another board, an SMMUv3 (`OdoDrive.Smmu.guard_keeps`); without either, none is connected.  For a disk that nobody has to trust, USB is the better choice.  Data: the guest that owns them, *Encrypted disks* below | Gap: VM16.5, VM17.12 to VM17.14.  That the bridge honours its windows waits for the hardware experiment VM4.9, and an SMMU for a board that has one |
| **A supply-chain attacker** | Upstream packages, actions and downloads | D17's gate; pins by commit and SHA-256 | `check_dependency_policy.py`; `setup_env.sh` checks each archive's hash before using it; CI actions pinned by SHA |

Out of scope: physical access to the board, its firmware and signed boot, and
faults in the hardware itself.

## Encrypted disks

Encrypting and authenticating a disk's data belongs in the guest.  Odo holds no key for it and needs no cryptography for it (D13).
Odo keeps one guest's blocks from another; it does not show that a disk returns what was written.

- For a Linux guest this means LUKS2 with authenticated encryption, which uses `dm-crypt` and `dm-integrity`.  The guest then
  finds data that the disk changed.
- **It does not find an old copy.**  A disk can give back what was once written there, and that passes the check.  A guest that must
  notice this has to keep a count or a hash somewhere else.
- This holds for every kind of disk: SD cards, USB disks and NVMe disks.  Windows and an SMMU protect memory, not what is on the disk.
- A write is safe only once a flush after it is done, and then only as far as the disk tells the truth.
- A disk can always withhold data or stop.

## Trust assumptions

- The seLe4n kernel enforces capability isolation and correctly implements
  the virtualization interface Odo uses (a proved kernel; see
  `docs/REGISTERED_DEBT.md`, "Kernel virtualization support").
- The hardware (Cortex-A76, GIC-400) behaves as architected; side channels
  are registered (*Side channels between guests*), not excluded by proof.
- The Lean 4.37.1 kernel checker, Lean's compiler to C, the C compiler and
  linker in its toolchain, and the pinned Rust 1.94.1 compiler are
  correct.
- The Rust around each proved core makes the calls the proofs assume, in their
  order.  That is reviewed and tested, not proved.
- For Lean-sha256's hash (D33): that its specification says what FIPS 180-4 means, by review and by
  NIST's test files, and that its Rust loops are the ones proved, by review and replay.
- For Lean-gz's decoder (D23), as its hand-back lists: that its specification says what
  RFC 1951 and RFC 1952 mean, by review and comparison with zlib; the loads and stores in
  its `Memory/Impl.lean`, each one line of C beside a Lean definition, whose machine code its CI compares with a list; that a C pointer
  to the caller's memory stands for the model's value; and the `unsafe` call in its Rust
  face.  It loads and stores eight bytes at any address, so all memory it is given must
  be normal memory, with the MMU on.  Its stack use and instruction counts are
  measured, not proved, and it has not run on a real board.
- Nothing else writes a kernel's file while it is loaded, nor the kernel from then until
  the guest's first instruction.  VM18.4 must prove this (T8).

## Design responses

| Threat | Response |
|---|---|
| Guest-controlled input reaches a parser | Every parser is a proved core: written in Lean, total, allocation-free, with explicit errors, proved against its specification |
| Memory corruption in the monitor | `unsafe` only to declare a linked core, in the bare-metal test programs, which are in no release, and in the entry and shared-memory modules of the runtime, by the compiler's own census; overflow checks on in release; no global allocator, and no allocation on a guest exit or an I/O path (D18) |
| A client returns a name it was given, after it ended, or one it made up | It is refused unless it names a slot held now, in that pool and in this run of the component (`odo_pool::Pool::resolve`) |
| A program writes control sequences to the console | It can send only trace records, which the console writes as fixed-length lines of digits (`odo_rt::trace`) |
| Guest RAM aliasing (one IPA, two frames; two guests, one frame) | Disjoint region map (`insert_preserves_disjoint`, `Disjoint.address_unique`); frame ownership by kernel capability |
| A compromised monitor | One monitor per guest, holding only that guest's capabilities |
| A guest is debugged without its owner's choice | Off unless the VM's row in the manifest asks (D22); a monitor already holds its guest's memory and registers, so a debugged VM gives its monitor nothing new, and gives other VMs nothing |
| Resource exhaustion by a guest | Fixed capacities and explicit `CapacityExhausted` errors; memory reserved per domain, so one VM's use is neither a limit on nor visible to another (WS-MM, to be built); scheduling budgets are the kernel's |
| Supply chain | No third-party crates or Lean packages (gated); seLe4n pinned by commit, and Cada's allocator cores and Lean-gz's decoder and Lean-sha256's hash each held to one; CI actions pinned by SHA; toolchain archives, the Linux kernel and the distributions' disk images that the test bench boots, pinned by SHA-256 |
| Spec/code drift (false assurance) | The running core is the proved Lean code, so there is no second copy of it to drift.  The Rust around a core, which loops over a table or makes several calls, is not that code: the proofs cover a Lean form of it, and replaying the specification's answers through the whole Rust face holds the two together; axiom audit |
