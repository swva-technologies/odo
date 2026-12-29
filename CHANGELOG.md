# Changelog

Newest first.  Every PR after v0.1.0 bumps the patch version
(`scripts/version_sync.py bump <x.y.z>`) and adds an entry.

## v0.4.2 — A guest that hangs is started again, and holds up nobody for long (WS-VM, VM16.12 ahead of the kernel)

- Every guest has a watchdog, off until the guest switches it on: Arm's generic one, which stock kernels know as `arm,sbsa-gwdt`, at `0x09020000` with INTID 41.
  `Odo.Spec.Watchdog` specifies it and the proved core `odo-core-watchdog` decides it.  A guest that does not pet it in time is warned, and after as much time again it is taken for hung
  (`unpetted`), which ends it.  With `restart = true` it is started again.  A guest that is held does not hang, since the watchdog counts what the guest counts.
- `odo-socket` waits for a guest that takes nothing only for a time that it is given, and once: then whoever sends to that guest is told at once that the connection is gone, until it takes something.
  This closes the debt row on it.
- On the test bench Linux loads its own driver for the watchdog, pets it and crashes, and is started again.  Meanwhile the Linux beside it is told that its stream is gone.  That driver comes from a third pinned
  package of Ubuntu's, `linux-modules-extra` (123 MB, fetched once).
- The device tree has the watchdog, and at most 6356 bytes.
- Eight new planted faults.

## v0.4.1 — A guest is held, goes on and is started again (WS-VM, VM18.2, VM18.5 and VM18.7 ahead of the kernel)

- `Odo.Spec.Lifecycle` says what happens to a guest as a whole, and the proved core `odo-core-lifecycle` decides it, in 19 instructions.  A guest that is held counts
  no further (`paused_count`), and nothing in the middle of its life moves its count (`count_step`).
- `restart = true` in a machine's row (flag 9 of the manifest, whose format stays `ODOMNFT4`) has a guest started again after it asks for it, hangs or breaks.
  A guest that keeps ending gets only as many starts as its allowance permits (`restarts_bounded`).  A guest without the flag stays off, as before.
- The test bench holds every guest for three seconds now and then, and starts one again while another runs on.  Its memory is cleared and loaded anew,
  its devices let go first, and the monitor's state for it is made from nothing.  A small guest looks for what it left behind, and Linux finds its disk as it left it, and the other
  guest reaches it again over the network and sockets.
- New in the debt register: the manifest does not say how often a guest may be started again, and the bench has one rate for all.
- Nine new planted faults.

## v0.4.0 — Guests open sockets to each other where the manifest permits it (WS-VM, VM16.10 ahead of the kernel)

- A machine with `sockets = true` (flag 8 of the manifest, whose format stays `ODOMNFT4`) has a virtio socket device, and Linux programs in it use `AF_VSOCK`.
  Two machines reach each other if both have one and their domains declare flows both ways.  A machine's number is its place in the manifest and 3.
- `Odo.Spec.Socket` proves that a packet goes only where its sender reaches (`delivered_respects_reach`), says who sent it (`source_is_the_senders`), that sockets
  add no flow which the labels forbid (`reach_respects_labels`), that a connection to anybody else is refused at once (`refused_at_once`), and that data arrives whole
  and in order (`carry_whole`).  The core is `odo-core-socket`: 33 instructions for a packet's header.
- `odo-socket` carries the packets from the sender's buffers to the receiver's, and keeps none.  A sender waits for a receiver that gives no buffers (debt register).
- **A window's pool begins at `0x41000000`** instead of `0x40e00000`, after the sockets' 2 MiB, so a description with a window has to be changed.
- The device tree has the new node, and its core, the validator and the guests' plans are proved again.  A word of the tree costs 237 instructions instead of 210;
  a tree is written once, before its guest starts.  The longest is 6232 bytes.
- On the test bench two Linux guests send each other a mebibyte each way over a socket, and find that a connection to the host or to a guest that is not there is refused.
- When a Linux check fails, the script now says which one at the end of what it prints.
- Eleven new planted faults.  The one that gives out random numbers too fast could hide on a busy machine, so the bench gives them out
  four times more slowly, 4 KiB a second, and the fault is 16 times too fast instead of twice.

## v0.3.10 — Several guests share one disk, each with its own parts of it (WS-VM, VM16.6 ahead of the kernel)

- A machine's disk is one or more extents of a real disk, one after another.  `Odo.Spec.Extent` proves that no request of a guest reaches a sector outside its own
  (`clientSector_in_extent`), and that whatever it writes, every other guest reads what it did before (`others_keep`).
- The proved core `odo-core-extent` finds a sector's place, and `odo_disk::Part` is a store of one guest's extents alone.
- **The manifest's format is `ODOMNFT4`.**  It has rows for disks, each with the program that serves it and its size, and for extents.  In the source form
  `disk = true` becomes a list such as `disk = [{ of = "store", first = 0, count = 8192 }]`, with the disk under `[disks]`.  Seven new reasons refuse a
  manifest: a sector in two extents and one past the disk's end are among them, and a machine and a disk's server between which information may not flow both ways.
- On the test bench two Linux guests have two extents each of one disk of 8 MiB, and the distributions have all of theirs.
- The debt register has three more rows: a part of a disk that several machines read, machines on one disk that must be apart, and a manager with authority over
  several labels (VM18), which seLe4n's planned authority policy would not allow.

## v0.3.9 — The planted faults that take the emulator to find have a job of their own on GitHub

- The Rust job took 21 to 40 of its 45 minutes, by the speed of the machine it got.  Its planted faults are in two lanes now: `rust` has what the host can
  find, and `emulator` what takes QEMU, 27 of the 153.  `--lane` and `scripts/test_gates.py` know both.  No check is gone.

## v0.3.8 — A test logs in to Ubuntu, Debian and Fedora: a console, a clock and random numbers on the guest's board (WS-VM, VM16.3, VM16.4 and VM16.11 ahead of the kernel)

- Every guest has a clock at `0x09010000`.  `terminal = true` in a machine's description gives it a console that it is typed to at, and `entropy = true`
  random numbers: flags 6 and 7 of the manifest, whose format stays `ODOMNFT3`.  Each has a pool of 2 MiB, or its place in the common pool.
- **A window's pool begins at `0x40e00000`** instead of `0x40a00000`, after those of the two new devices, so a description with a window has to be changed.
- The device tree has the three nodes, and its core is proved again (`words_eq`, `read_words`, `length_eq`, `valid_iff`).  So are the validator and
  the guests' plans (`pool_there`, `common_there`, `board_valid`).  A word of the tree costs 210 instructions instead of 180; a tree is written once, before
  its guest starts.  The longest is 5984 bytes.
- `scripts/run_distribution.py` logs in to the three distributions at the guest's console.  It checks the console's size, 5000 random bytes from the device,
  and the time from the clock, and switches the machine off.  Fedora's machine has no random numbers on the bench (see below).  Ubuntu's image has no driver for the clock, so there it does not look at the time.
- The published images have no user who can log in.  `scripts/seed_disk.py` adds a partition of 1 MiB to the copy of the disk, and the image's own `cloud-init`
  makes a user from it.  Nothing else in the image is changed.
- With random numbers from the firmware on, a distribution's kernel puts itself at a random address and separates its page tables from its programs'
  (KASLR and KPTI).  It starts more slowly on the emulator for it, so each may now take 8 minutes.  Fedora then gave up on its disk, for
  which it waits 45 seconds, so its machine on the bench goes without random numbers.  What this costs on a Raspberry Pi 5 is not measured.
- `odo-bench-init` checks from inside Linux that 32 KiB typed back at the console come whole, and that random numbers come no faster than they may.
  `odo-bench-guest` reads and sets the clock.
- Six new planted faults.
- `CLAUDE.md` says how pull requests are stacked, so that one that merges makes no conflict in the next.

## v0.3.7 — SHA-256 comes from Lean-sha256, which lean-boot uses too (WS-VM)

- Decision D33: Lean-sha256 is a first-party dependency, pinned to one commit (its version 0.3.0, which has no trusted load or store), as Cada and Lean-gz are.  Odo and lean-boot
  each had a copy of the same specification, functions and proofs, and Odo's copy is now that repository.
- `Odo/Sha256`, `odo-core-sha256` and their vectors are gone.  `lean-sha256` has the same `digest` and `digest_of`, from the same
  Lean code.  Its own checks replay the same vectors on the host and the target, hold the same budget of 80 instructions a byte,
  and add NIST's published test files.
- What `Odo.KernelLoad` promises is the same.  It now names `LeanSha256.Spec.digest`, whose `State.word` was `manifestWord`.
- The dependency gate accepts the crate `lean-sha256` and the Lake package `LeanSha256` at that commit and no other.  The axiom
  audit covers the library, the module audit lets a specification import only what it specifies, and
  `tests/TheoremSurface.lean` restates the theorems that Odo relies on.
- Seven new planted faults.  The two about the hash core and its loops moved with the code.

## v0.3.6 — A console, a clock and random numbers for guests: the cores and services (WS-VM, VM16.3, VM16.4 and VM16.11 ahead of the kernel)

- `odo-core-clock`, a real-time clock that a guest reads and sets, of the type that lean-boot and Linux drive (PL031).  It keeps one word, how far its guest
  is ahead of the host, and has no alarm.  Proved: `read_eq_spec`, `write_eq_spec`, and that a clock that was set goes on from there
  (`read_after_set`).
- `odo-core-allowance`, how much of a scarce thing each guest may take.  Proved: whatever a guest asks for, it gets no more than its rate and one burst
  (`run_bounded`), and one that waits as long as it is told gets something (`delay_correct`).  It keeps one word for each guest.
- `odo-entropy`, a virtio entropy device that gives no more random bytes than the allowance, and none twice.  Where the bytes come from is a trait: the
  test bench will take the host's, and the Pi 5's generator is odo-drive's to drive.  It gives a buffer back when it is full: the driver of Ubuntu
  24.04's kernel (6.8.0-151) waits for ever after a part of one that was not.
- `odo-terminal`, a virtio console that carries typed text in and text out, a limited number of bytes at a time.  Its configuration is proved
  (`space_consoleWords`).
- None of them allocates.  No guest's board has them yet; that is the next step.
- Eight new planted faults.

## v0.3.5 — Cada v0.19.2: grants set aside fewer ids and slots, and merge as little as they can (WS-MM)

- Cada is pinned at `c0c61df` (v0.19.2), for Cargo and Lake.  It delivers the three things Odo asked for, now needs Y12 to Y14 of
  the memory plan.  Its Lean files have the same layout as Odo's, so the imports changed and no name did.
- **What `ask` promises changes.**  A demand that needs merges used to set aside two ids and two slots for every split the tree
  still had room for.  It now sets them aside for Cada's `mostSplits`: the exact number when no merge is needed, and otherwise
  at most what lies between the largest free block and each block wanted.  `ask_accepts_iff` and `ask_accepts_iff_counted` name that number, so demands that were refused
  for want of ids or slots are admitted.  `splitsFor` and `splitsFor_runs` are gone.
- `next` goes for the block that needs the fewest merges (Cada's `planCheapest`).  A merge gives its two ids and two slots back
  at once.
- No other promise about grants changes.  `split_has_room`, `admitted_step`, `admitted_finishes` and `returnAll_restores` hold as before.
- The module audit knows Cada's new layout: a `Spec` may import the `Spec` files of Cada's units and nothing else of Cada.  Three
  more cases in `scripts/test_gates.py`.
- `tests/TheoremSurface.lean` restates what Cada v0.19.2 adds.
- The memory plan uses the additions: a block's number names its capability's slot (MM3.3, MM6.1), and a manager that restarts
  gives Cada all its untypeds, divided ones too (`from_all_blocks`, §4.8), so the loss of a divided block's capability is seen.

## v0.3.4 — odo-drive has a driver for NVMe disks (WS-VM, X20, documents only)

- Need X20 is met at odo-drive `399f4cd` (its v0.1.17), for the SD card, Ethernet, USB and NVMe disks, on emulated machines and
  not on a real board.  Odo still adds the dependency with VM16.5.
- Decision D32: the first release serves an NVMe disk on the external connector, and waits for a test on a real board that the connector's
  bridge confines it.  The new row VM17.12 builds it, VM4.9 has the test, and F5 says why only a real board can tell.
- VM16.5 names two more of the caller's duties, the chip's true kind (C13) and a pause for the SD card's registers (C14).
- The threat model has a hostile disk.  Encrypting and authenticating a disk's data belongs in the guest, and does not find an old copy
  that the disk gives back as new.  VM21.5 puts this in the user guide.

## v0.3.3 — Debian 13 and Fedora 45 boot from their own disk images on the test bench (WS-VM, VM15.4 and VM16.15 ahead of the kernel)

- The two distributions whose kernels know no restricted pools start unmodified under Odo's monitor, through lean-boot, up to their login
  prompts, with two processors and 512 MiB.  Tier 3 boots them beside Ubuntu 24.04.  `guests/distributions.json` pins their images, and
  `guests/debian.toml` and `guests/fedora.toml` describe the machines.
- **The devices' common pool** (D27, "the window" in the plan): such a guest's disk and network device share the first bytes of its RAM, 35 MiB here, and
  reach nothing else.  Its device tree says that they reach memory by a bus of their own, reserves the pool for the firmware to see, and keeps
  Linux's area for large buffers out of it.
- `Odo.Spec.DeviceTree` now has the memory that a tree reserves: `write` takes it, and `read` gives it back with the tree (`read_write`,
  `read_words`).  The core is proved again (`words_eq`, `length_eq`, `valid_iff`).  A word costs 180 instructions instead of 108, and a tree is
  written once, before its guest starts.  The longest tree is 5364 bytes.
- A machine's flag 5 in the manifest says that its devices have a common pool, `common_pool = true` in the description.  The validator wants it as the
  first region of the machine's RAM, up to 1 GiB, with all other RAM private (`common_there`), for a machine that has a disk or a network device
  and no window.  `pool_there` is about the other machines now, and `commonPool_fits` and `board_valid` hold for all.  The format stays
  `ODOMNFT3`: a manifest without the flag means what it meant, and older validators refuse the flag.
- `odo_core_device_tree::Devices` says which pool each device has, and the monitor and the bench both ask it.
- Four new planted faults.  Two more were tried by hand, because each takes a boot: Debian with a pool of the disk's own, and a tree that says that
  the devices reach all of RAM.

## v0.3.2 — Ubuntu 24.04 boots from its own disk image on the test bench (WS-VM, VM16.15 ahead of the kernel)

- The disk image that the distribution publishes starts unmodified under Odo's monitor: lean-boot finds the boot loader on the disk, and
  Ubuntu comes up to its login prompt, with two processors, 512 MiB and the disk's pool.  `scripts/run_distribution.py` checks it in Tier 3.
  `guests/distributions.json` pins the image, and `guests/ubuntu.toml` describes the machine.
- The device tree tells a guest with the development console to write there (`stdout-path`), and gives that console a clock, because
  Linux does not use it without one.  The core is proved again, and `read_words`, `words_eq` and `valid_iff` hold as before.
- Every tree now holds the names of all properties that any guest's tree has.  `Odo.Spec.DeviceTree.write` takes the names,
  and `read_write` holds for any list of them that has those of the tree.  The longest tree is 5228 bytes.
- The bench serves a disk from a file on the host, and prints what a lone guest writes at once and not by whole lines, since a
  prompt does not end its line.
- A guest of the bench may have no command line of its own.
- Linux's own console driver now prints on the bench too, so the two older Linux tests no longer keep the early console beside it.
- Three new planted faults, two of them in the pins.  Three more were tried by hand, because each takes a boot: a disk read at the wrong place, a disk
  that forgets what is written, and a console clock that Linux does not know.

## v0.3.1 — The manifest describes a whole guest, and the test bench starts Linux from it (WS-VM, ahead of VM12.12 and VM16.23)

- A machine's row names its command line, and says whether it has a disk and the development console, the address of its
  network device, and what an access to an address where nothing is does.
- A machine's RAM is its regions put one after another.  Every device has its pool where the device tree says
  (`pool_there`), only pools may be shared unless the machine is marked exposed (`shared_is_pool`), and a window's pool holds
  every picture that is kept (`windowPool_fits`).
- Six more reasons to refuse a manifest: an address that is none, two machines with one address, no virtual CPU or more than
  four, a shared region that is no pool, a device without its pool, and RAM of a size no guest can have.  `check_iff` and
  `validate_eq_spec` hold as before.
- **The manifest's format changes.**  It starts with `ODOMNFT3`.  `scripts/make_manifest.py` writes it, and
  `examples/two_guests.toml` has the new fields.
- New unit `Odo.Spec.GuestPlan`: what the manifest says of one machine, and a proof that its board is one that a guest can have
  (`board_valid`).  `odo_core_manifest::Manifest::plan` gives it to Rust, and `Manifest::flows` the ports of the switch
  (`Odo.Spec.Switch.ofManifest`).
- `odo_monitor::Board` is what one guest has, made from its plan.  `start::prepare` and `Machine::new` both take it, so the device
  tree and the monitor cannot differ.  The kernel, the initial file system and now the command line start only with the manifest's hashes.
- The test bench has no description of its guests of its own.  It reads a boot bundle and starts each run from a manifest,
  Linux alone and two of them side by side.  `scripts/bench_bundle.py` makes the bundles from `guests/small.toml`,
  `guests/linux_alone.toml` and `guests/linux_beside.toml`.
- The manifest does not say which program serves a disk or carries the frames; `docs/REGISTERED_DEBT.md` has a row for that.
- Eight new planted faults.

## v0.3.0 — Two Linux guests talk with each other on the test bench (WS-VM, VM16.8 and VM16.9 ahead of the kernel)

- New proved core `odo-core-switch`: where a frame between machines goes.  Each machine has one address, which Odo chose, and the
  switch learns none.  A frame goes only where frames may flow from its sender (`forward_respects_flows`), which a manifest's
  labels then permit (`forward_respects_labels`), and only under the sender's own address (`source_is_the_senders`).  What a
  machine receives does not depend on anyone who may not send to it (`heard_from_flows_only`).
- New crate `odo-switch`: keeps up to a fixed number of frames for each machine.  One that finds no room is lost, and its sender
  is not told, because that would be a way back where only one direction is permitted.
- New crate `odo-network`: serves a virtio network device, without offloads.  It copies a frame out of the guest's memory once,
  before the switch looks at it.  The proved core of `odo-core-virtio-device` says whether a packet is one and whether it fits
  (`network_eq_spec`, `networkFits_eq_spec`).
- Neither crate has `unsafe` code or allocates.
- The board, its proved device tree and the monitor have a network device with 2 MiB of the guest's RAM for itself, from
  `0x40800000` on.  The window's memory now begins at `0x40a00000`.  The longest tree is 4992 bytes.
- The two Linux guests that run side by side send each other a mebibyte each way over TCP.  Each also sends frames as somebody
  else, and neither receives one.
- A guest cannot reach the outside yet (VM17.7), and the manifest does not name a machine's address yet; `docs/REGISTERED_DEBT.md`
  has a row for that.
- `odo_monitor::Machine::new` takes the disk's size and the network address together, as `Particulars`.
- Eleven new planted faults.

## v0.2.21 — odo-drive's three drivers are done (WS-VM, X20, documents only)

- Need X20 is met at odo-drive `f58a063` (its v0.1.11), for the SD card, Ethernet and USB, on emulated machines and not on a
  real board.  VM17.8 and VM17.9 no longer wait for a fix.  Odo still adds the dependency with VM16.5.
- VM16.5 names the caller's duties, now C1 to C11.  It starts with the SD card's slot fixed at 3.3 volts.
- VM17.8 takes the numbers of the USB 2 ports from the controller.

## v0.2.20 — Two Linux guests, each in a window, on the test bench (WS-VM, parts of VM16.23 to VM16.25)

- `odo-bench` runs two guests side by side, each on processors, in memory and with a disk of its own.  Both are Ubuntu's unmodified
  kernel.  Each draws in its own window on one screen, and hears only what is typed while its window has the focus.
- New crate `odo-compositor`: draws the windows, their frames with name and color, the bar and the pointer, as the proved core of
  `odo-core-windows` says.  It has letters of its own.
- New crate `odo-seat`: a digit or a click chooses the window that hears, while Odo has the focus.  A guest is told where the
  pointer is in its own picture, and of a wheel or a button that goes down only there.  The proved core of `odo-core-focus` decides who is told.
- Neither crate has `unsafe` code or allocates.
- The bench checks the pixels of each screen it draws, without asking the code that drew it.  `scripts/run_linux_guest.py` keeps
  one of them as `screen.png`.  Each guest refuses a key or a movement that was not meant for it, and what the other wrote to its disk.
- Each processor of the bench has a stack of 1 MiB, where it had 256 KiB.  With two guests the first processor's stack reached into
  the next one's, and now and then a guest became very slow or the bench stopped.  Now the bench stops if a stack reaches its end.
- The whole screen is drawn again for each change, and a guest's own pointer picture is not shown.  Both are left for VM16.23.
- The planted faults of the Rust lane share what is already compiled, where each compiled everything again: 16 minutes instead of 28
  on the same four processors.  CI allows that lane 45 minutes instead of 30.  `scripts/run_linux_guest.py` can run one part alone.
- Eight new planted faults.

## v0.2.19 — Linux draws and hears keys on the test bench (WS-VM, parts of VM16.23 and VM16.24)

- Ubuntu's unmodified kernel, with its own drivers, finds a screen of 1024 by 768, a keyboard and a pointer under Odo's monitor.
  A program in it draws a picture and then changes a part, and the bench sees both whole.  The bench types a script, takes the
  focus away in the middle, and the program hears what is for the guest and nothing else.
- New proved core `odo-core-virtio-input`: what a keyboard and a pointer answer their driver, and how an event is written
  (`space_words`, `question_correct`, `event_correct`).
- New crates without `unsafe` and without allocation: `odo-screen` serves a guest's screen device, `odo-input` its keyboard and its
  pointer, and `odo-buffers` is what they and `odo-disk` share.  A guest that takes no events loses some, and is told afterwards
  which keys are held and where the pointer is.
- The board, its proved device tree and the monitor have a second pool for the window's devices, of any size in steps of
  2 MiB.  The size does not come from the manifest yet.
  A late word of the tree costs 107 instructions to find, where it was 54, so its budget is 128 and not 64.  A tree has at most
  1186 words and is written once, before the guest starts.
- The monitor answers the registers of four virtio devices.  `odo_monitor::Disk` is now `odo_monitor::Backends`.
- `guests/linux.json` pins a second package, Ubuntu's drivers for the same kernel.
- A finding: this kernel copies the whole picture for a small change that a program reports (`DIRTYFB`).  So the program asks the
  driver itself for a copy of the part, without which no test of Linux's reached the middle of a piece of memory.
- Seven new planted faults.

## v0.2.18 — Which machine hears the keyboard (WS-VM, VM16.21)

- New proved core `odo-core-focus`: one keyboard and one pointer, and the listener that hears them, which is a machine or Odo itself.
- Nobody but the listener is told anything (`event_reaches_focus_only`).  Escape, pressed while Control and Alt are held, is told
  to nobody and gives the focus back to Odo (`chord_reaches_nobody`).  The machine does hear Control and Alt.
- After any run of events and changes of the focus, a listener believes that a key is held only if it has the focus, was told of
  the key, and the key is held (`believed`, `focus_change_releases`).  A key that is held while the focus changes is not told to
  the machine that gains it.
- A machine that lost events, because it did not take them in time, can be told what is held now (`settle_settles`).
- Three planted faults.  No program serves the keyboard yet (VM16.24).

## v0.2.17 — What a guest's screen device does, and where it copies (WS-VM, VM16.20)

- New proved core `odo-core-display`: a guest's screen device.  A guest makes pictures, attaches its memory to them, and asks for
  parts to be copied into slots that are its own.
- Whatever the guest asks for, what is copied comes from memory that it attached to a picture, and goes to that picture's bytes in
  the picture's own slot (`copy_in_bounds`).  A copy takes at most one round for each line and each piece of memory (`copy_rounds`).
  Only a machine's own pictures keep it from making another (`create_iff`).
- The core reads the commands of `Odo.Spec.VirtioGpu` as `parse` does (`command_correct`), and refuses each with the answer it is due.
- Measured, and written down in the desktop plan: Linux's driver works with its pictures in a restricted pool, but the pool must hold
  every picture whole.  At 1920 by 1080 the 8 MiB that the disk has are not enough.
- The target's test program holds a copy to an instruction budget for each line.
- Three planted faults.  No program serves the device yet (VM16.23).

## v0.2.16 — Which machines have a window, and who draws each pixel (WS-VM, VM16.18, VM16.19)

- The manifest has two more tables: the desktop, which names the program that draws the screen and the one that hears the
  keyboard and the pointer, and the windows.  A window has its machine, a name, a color, a largest size, a number of picture
  slots, the region they are in, and whether its machine hears.
- The proved validator checks them, for eight more reasons to refuse a manifest.  `check_iff` and `validate_eq_spec` hold as
  before, for the longer tables.  New theorems: `look_unique` (no two windows show the same name in the same color),
  `window_unique` and `pictures_own`.
- A window's pictures are held by its machine's side and not by the screen's program, as the desktop plan had it: the screen
  is above every isolated VM, so the kernel would not have let it answer.  The plan is changed to match.
- **The manifest's format changes.**  It starts with `ODOMNFT2` and twelve words.  `scripts/make_manifest.py` writes it, and
  `examples/two_guests.toml` has two windows.
- New proved core `odo-core-windows`: the windows on the screen, and who draws a pixel and those to its right.  Every pixel has
  one owner (`pixel_has_one_owner`), and a machine's picture is seen only inside its own place, never in the bar, in a frame or
  over a window in front of it (`frame_is_ours`).  Every window is wholly on the screen, whatever place was wanted.
- The target's test program holds the core to an instruction budget for a pixel behind 16 windows.
- Four planted faults.

## v0.2.15 — What a guest's screen, keyboard and pointer say (WS-VM, VM16.17)

- New specification `Odo.Spec.VirtioGpu`: the commands of `virtio-gpu` without 3D, for one screen, and their answers.
  A command that makes sense by itself is read as itself (`parse_bytes`), what is accepted does make sense by itself
  (`parse_valid`), and an answer has the fence of its command (`answer_fence`).
- New specification `Odo.Spec.VirtioInput`: a keyboard and a pointer, what they tell a guest's driver of themselves, and
  their events.  A device says only what it told its driver that it has (`said_is_announced`), and nothing in an accepted event is
  passed over (`parse_sound`).  Neither has lights, so a guest cannot send anything through its keyboard.
- Specifications only: no code uses them yet.

## v0.2.14 — Several processors for a guest on the test bench (WS-VM, D31)

- Ubuntu's Linux runs with four processors under Odo's monitor.  Its processors go off and on again, wake each other with
  interrupts, sleep by a timer each, and take a disk's interrupts in turn while Linux moves them from one to the next.
- `odo-bench` runs each of a guest's processors on a processor of the emulated machine.  They ask the monitor one at a time.
- An interrupt that one processor sends another waits until that one has a turn, and is then received.  The monitor knows only
  what a running processor had done at its last turn, so one that is sent in the meantime would otherwise be taken for the one
  before it and be lost.  `Odo.Spec.Distributor.received` is new, `send` changes, and `send_received` states that nothing is lost.
  The proofs about the linked core hold again; a new function of it is `odo_core_distributor_received`.
- An interrupt that the processors share and that moves to another is offered there only when the first has given it back.
- `Machine` takes the number of processors, and names the one that each call is about.  New: `is_due`, `arrived`, and the replies
  `Start` and `Stop`.
- Registered: what the monitor can miss of a shared interrupt whose holder runs.
- Three planted faults.

## v0.2.13 — odo-drive's Ethernet driver is done, and RP1 is emulated (WS-VM, X4 and X20, documents only)

- Need X20 is met for the SD card and Ethernet, at odo-drive `cf50e0c` (its v0.1.7).  Both ran on emulated machines
  and not on a real board.  The USB driver is merged, but not usable on a DWC3 until a fix, and VM17.8 and VM17.9 wait for that.
  Odo still adds the dependency with VM16.5.
- Need X4 is met: rpi5_machine emulates RP1 with its Ethernet and both USB controllers, since `0da91e0`.  Its plan
  calls that milestone done at `1d0ec36`.  The risk that this comes late is removed from the plan.
- Need X19 is met too: rpi5_machine has the firmware's framebuffer, up to 1024 by 768 at 32 bits.  The plan had it as not done.

## v0.2.12 — A disk for Linux on the test bench (WS-VM, D31)

- Ubuntu's Linux reads a disk under Odo's monitor, writes all of it, and finds that again after a restart.
- A guest's device tree can name a disk and its pool, the first 8 MiB of RAM.  `words_eq`, `read_words` and `valid_iff` are proved
  again.  The longest tree has 4,232 bytes, from 3,876, and a word of its strings takes 54 instructions, from 45.
- The monitor answers the disk's registers, and tells what serves it (the trait `Disk`) of the queue, of requests, and when to let
  go.  Nothing that the guest starts from is in the pool.
- `odo-bench` serves the disk with `odo-disk`, from its own memory.
- The Linux that is tested is `6.8.0-151`, from `6.8.0-31`, which stops at the first device with a pool.  The package comes from
  Ubuntu's archive of past days, which keeps it.
- Four planted faults.  One more, tried by hand: a Linux that is not told of the pool gets nothing from the disk.

## v0.2.11 — A directory for each component's Lean: the last ones, and the rule (WS-VM)

- `Manifest`, `Grant` and what was in `Odo.System` move into the layout of v0.2.5, so every module is in a unit.  Those that need
  seLe4n's model are `Authority`, `Delivery`, `Grant` and `Manifest` of `Odo/System/`.  Every declaration keeps its name, statement
  and proof, and the C of the manifest's core is the same.
- The list of modules that had not moved is gone, with the two rules of the module audit that were about it and their planted faults.
- `CLAUDE.md` states the layout, and the development guide describes it.
- `tests/CompiledCode.lean` no longer counts the syntax that a `macro` declares.

## v0.2.10 — A disk's requests, proved and served (WS-VM, D31)

- New proved core `Odo.Core.VirtioDevice` with its face `odo-core-virtio-device`: what a disk does with a request, and
  what a guest reads of a device's configuration.  Every sector that a request reads or writes is one that the disk
  has (`block_eq_spec`, `action_in_capacity`, `configuration_eq_spec`).
- `odo-disk` takes requests from a queue, does them on a store and gives them back.  It reads each byte once,
  allocates nothing and serves a limited number of requests at a time.  Nothing uses it yet.
- Two planted faults: a request that runs past the last sector, and a failed read that the guest is told was filled.

## v0.2.9 — A directory for each component's Lean: program files, bundles and messages (WS-VM)

- `Elf`, `Bundle` and `Message` move into the layout of v0.2.5.  Every declaration keeps its name, statement and proof, and
  the C of the three moved cores is the same.
- 11 modules have not moved yet: the manifest, memory grants and `Odo.System`.

## v0.2.8 — Linux boots on the test bench (WS-VM, D31)

- `scripts/run_linux_guest.py` boots Ubuntu 24.04's own kernel, unmodified, twice under Odo's monitor: once to a
  restart and once to power off.  Tier 3 runs it, in about 12 seconds.
- `guests/linux.json` pins the kernel's package by its hash.  Odo loads the kernel as a file and links none of it.
- `odo-bench-init`, the one program in that Linux, is ours and uses no library.  It checks 64 MiB of memory, that a
  sleep lasts as long as asked, that the timer's interrupts end it, and that a busy program loses its turn.
- The bench gives its guests 256 MiB of RAM, from 64 MiB.  A page in memory now also says which guest runs.
- Three planted faults: a Linux that restarts because it panicked, and a package with another hash or from elsewhere.

## v0.2.7 — A directory for each component's Lean: memory, power calls, interrupts and virtio (WS-VM)

- `MemoryMap`, `Power`, `Distributor`, `Delivery`, `VirtioTransport`, `Virtqueue` and `VirtioDevice` move into the layout of
  v0.2.5.  Every declaration keeps its name, statement and proof, and the C of the five moved cores is the same.  Six
  private lemmas of the virtio proofs became public.
- The distributor's refinement has four parts, in `Odo/Distributor/Refinement/`: `Bits`, `Banks`, `Registers` and `Run`.
- 20 modules have not moved yet.

## v0.2.6 — Interrupts and timers for a guest on the test bench (WS-VM, D31)

- The monitor offers a guest its interrupts: those of its two timers, and those the processor sends itself.  The proved
  distributor decides which, and `Machine::settle` takes back what no longer stands, offers what is most urgent and says when the
  emulated timer wants the next turn.  What this needs of the kernel is the trait `Interface`.
- `odo-bench` keeps the offers in the GIC's list registers, gives the guest the hardware's half of the controller, and holds
  a guest that waits until an interrupt or a deadline comes.  A guest that waits for nothing ends the run.
- A guest's device tree names its interrupt controller, its timer and, if it has one, its development console
  (`Odo.Spec.Board`, `words_eq`, `read_words`).  The longest tree is 3,876 bytes, and a word of its strings takes 45 instructions, from 41.
- `odo-bench-guest` makes 58 checks, from 40.  Four planted faults join the gates' own tests.  One more, tried by hand, showed that a
  check could not fail, because the guest left too often by itself.  Now it waits without leaving.
- For seLe4n: a monitor must be able to ask how far a guest has got with an interrupt and to take one back.  Its plan has no call
  for either (a row in the debt register).

## v0.2.5 — A directory for each component's Lean: the first thirteen (WS-VM)

- What is specified, how it runs and what is proved of it now stand together.  A component is a directory, a unit, with up
  to four files: `Spec`, `Impl`, `Refinement` and `Theorems`.  `tests/Layout.lean` describes the layout.
- Moved: `Lanes`, `GuestMem`, `Decode`, `Exit`, `Exception`, `SystemRegister`, `Timer`, `Console`, `KernelImage`,
  `DeviceTree`, `Board`, `KernelLoad` and `Sha256`.  Every declaration keeps its name, statement and proof, so
  `Odo/Timer/Impl.lean` declares `Odo.Core.Timer`.  Five private declarations of the device tree became public.  The C of
  the eight moved cores is the same.
- `tests/ModuleAudit.lean` now holds each file to its imports: a `Spec` imports only `Spec`, and only a `Theorems` imports a
  `Theorems`.  No specification reaches a core through other modules either.  The 41 modules that have not moved are on a
  list that only shrinks.
- New audit `tests/CompiledCode.lean`: all that an exported function reaches is in an `Impl` file, and no definition written
  in a `Refinement` or `Theorems` file is compiled.  Those definitions are `noncomputable` now.
- Fifteen more planted faults for the two audits.

## v0.2.4 — The monitor runs its first guest, on a test bench (WS-VM, D31)

- `odo-monitor` is the monitor's first form: it puts a guest's kernel, initial file system and device tree in its RAM,
  and answers its exits by asking the proved cores.  A guest has one processor, and nothing interrupts it yet.  The
  crate makes no kernel call and has no `unsafe`; what it needs of the kernel is the trait `Exited` and its `Reply`.
- `odo-bench` stands in for seLe4n, which cannot run guests yet (D31).  It is a test program at EL2 on QEMU's `virt` machine: second
  stage, trap configuration, world switch.  `unsafe` may live there too.  It proves nothing and isolates nothing.
- `odo-bench-guest` is a guest that makes 40 checks of its machine: loads and stores to devices and to nothing, undefined
  instructions, identification registers, power calls, the physical timer, and that nothing else changes.  The bench
  runs it before and after a reset, and once more to be stopped at an address where nothing is.  Tier 3 runs it.
- New proved core `Odo.Core.Console` with its face `odo-core-console`: a PL011 that only transmits, for VM12.10.
- New in `Odo.Core.Decode`: `loaded`, what a load that a device answers leaves in its register, extended by sign or by zeros
  (`loaded_eq_spec`).  `Access::loaded` calls it.
- Six planted faults.  One of them showed that the guest's checks of undefined instructions could not fail, which is corrected.

## v0.2.3 — odo-drive's SD card driver is done (WS-VM, X18 and X20, documents only)

- Need X20 is met for the SD card: odo-drive's proved driver is merged at `204b285` (its v0.1.2).  It ran on two
  emulated machines and not on a real board.  USB is being built, and Ethernet has not started.  Odo adds the dependency
  with VM16.5.
- Need X18 says what each driver needs where devices do not snoop the caches.  Cleaning and invalidating
  would be enough for the SD card and USB.  Ethernet needs uncached memory for its descriptor rings.

## v0.2.2 — Virtio devices that keep to their pool and finish a reset, and 39-bit guests (WS-VM)

- A confined virtio device offers and requires `VIRTIO_F_ACCESS_PLATFORM`, and its queues are checked against its
  own pool and not all of the guest's RAM (`confined_in_pool`, `confined_agrees`).  The Rust face keeps the pool:
  `Transport::new` is replaced by `Transport::confined` and `Transport::exposed`.
- A reset of a running device shows as finished only once the device has let go of its queues.  Until then the status
  register reads as `DEVICE_NEEDS_RESET`.  `zero_after_run` proves that where it reads 0, the device holds none.  Turning off one
  queue works the same way.  New effects `Release`, `Wait` and `Stop`, and new calls `released` and `stopped`.
- A guest's RAM ends below 2^39 and no longer 2^40, as decision D6 has it.  That debt row is closed.
- The vectors of the transport cover both, and two planted faults check that the replay notices.

## v0.2.1 — A desktop in the first release, planned (WS-VM, D28 to D30, documents only)

- Decision D28: several VMs share one screen, keyboard and mouse.  The new
  [desktop plan](docs/planning/ODO_DESKTOP_PLAN.md) has the parts, what is proved about them, and what is trusted.
- New rows VM16.17 to VM16.25 (specifications, window, display and focus cores, the services, a gate) and
  VM17.8 to VM17.10 (USB, keyboards and mice, a gate).  The stretch row for other USB devices and the 40-pin header is now
  VM17.11.  The plan's count of rows was one short and is corrected.
- Decision D29: on a machine with a desktop, native drivers run the board's own USB and Ethernet.  The two share one
  window onto memory, so a guest that held either could read the user's typing.
- Decision D30: the USB, Ethernet and SD card drivers get a first-party repository of their own, odo-drive (need X20).  They are
  written for kinds of controller and not for one board.
- New needs: X18, memory that a driver can share with a device that does not snoop the caches, which the SD card
  driver needs too; X19, a framebuffer in rpi5_machine.

## v0.2.0 — lean-boot 0.10.0, and a smaller window (WS-VM)

- lean-boot is pinned at `7222794` (0.10.0).  It reads the window from the device tree and keeps its own queues
  and buffers there, so the design no longer needs a restricted pool of 1 MiB for the firmware.
- The window shrinks from 70 MiB to 36 (D27), 35 for a guest of 512 MiB.  Linux then takes a bounce buffer of 32 MiB, and in
  the tests no ordinary memory was found beside it.  A window of 64 MiB would hold 25 MiB of ordinary memory.
- The guest firmware plan says what the device tree must contain for lean-boot 0.10.0, and why Ubuntu 24.04
  needs a pool: its kernel puts the bounce buffer outside a window.
- New row VM16.16: a disk for the firmware's variables, so that they outlast a restart.  It waits for lean-boot's contract.
- The minor version goes up because the owner asked for it.  No interface of Odo changes, and nothing here has run under Odo or on
  hardware.

## v0.1.46 — Cada v0.15.1: a block tree from its leaves (WS-MM)

- Cada is pinned at `baa7240` (v0.15.1), for Cargo and Lake.  Need Y9 (`from_blocks`) is met,
  and with it everything the memory plan asks of Cada.
- `tests/TheoremSurface.lean` restates what a manager that restarts will rest on (MM6.5): which
  lists of blocks are accepted, that the tree has exactly those blocks, and that the leaves of a
  tree in any order give that tree back, for the specification and for the compiled core.
- Nothing calls `from_blocks` yet.  MM6.5 waits for MM6.4 and for a kernel call that reads an
  untyped (X17).

## v0.1.45 — Cada v0.15.0: named pools and constant sizes (WS-MM)

- Cada is pinned at `11318cd` (v0.15.0), for Cargo and Lake.  Needs Y10 and Y11 are met; Y9
  (`from_blocks`) is open.
- `odo-pool` starts its pools with a name, and Cada's core compares the name of a ticket, with
  a proof.  The two comparisons in Rust are gone.  A start that is refused for its size or its
  memory uses up no name.
- `odo_pool::words` and `words_with_runs` are Cada's own answer.  They take `u32` and return
  `None` for a pool that cannot be, so an array sized for one does not compile.
- `tests/TheoremSurface.lean` restates `other_name_stale`, `named_run_eq`, `call_counts` and
  `take_never_refuses`.
- Five lemmas about Cada's block tree that Odo proved for itself are now Cada's, and Odo's
  copies are gone.

## v0.1.44 — The seLe4n crates Odo links are MIT-licensed

- seLe4n is pinned at `9f2b7b9` (v0.37.200), for Cargo and Lake.  Its user-space crates
  `sele4n-types`, `sele4n-abi` and `sele4n-sys` are MIT there, and their code is the same as
  at the last pin, `7658450`.  `README.md` and D26 say what is still under the GPL.
- Need X6 is met: seLe4n's Lean runtime is a crate of its own.  Odo does not link it.

## v0.1.43 — A window for guests whose kernels lack restricted pools (WS-VM, D27, documents only)

- The guest firmware plan has a better way for Debian 13 and Fedora 45 than opening all of their
  memory.  The device tree limits the virtio devices to a window of 68 to 70 MiB, and the stock kernel copies
  through its own bounce buffer there.  Both unmodified images start and do disk I/O on a
  QEMU whose devices refuse every address outside the window.
- The plan compares it with four other ways.  Mapping the pages of each request costs about ten times
  the instructions of the copy it saves, by seLe4n's own map and unmap calls in emulation.
- Decision D27: the owner chose the window for these guests.  Rows VM15.4 and VM16.15 carry it.
  Nothing here has run under Odo or on hardware.

## v0.1.42 — Odo is under the MIT license

- Decision D26: `LICENSE`, the Rust workspace's `license` field and every file's SPDX line now
  say MIT.  Versions up to 0.1.41 stay under GPL-3.0-or-later.
- seLe4n is still GPL-3.0-or-later.  `README.md` says what that means for a program that
  links its crates.

## v0.1.41 — Cada v0.14.1, and who waits for a device (WS-MM)

- Cada is pinned at `810a601` (v0.14.1), for Cargo and Lake.  A pool's slot can now be closed
  as well, so two pool theorems that Odo restates count the closed slots too.
  `counts_without_close` keeps the old sum for a pool on which `close` is never called.
- Need Y8 is met: Cada's core computes `most_divided`, and `mostDivided_eq` proves it.
  `splitsFor_runs` now names only what the compiled calls answer, also where `splits` refuses.
- `tests/TheoremSurface.lean` restates what Cada promises of `close`, `reuse` and `next_used`.
- The memory plan (§4.7) says who waits for a device that may still write to a client's buffers:
  the backend that drives it.  It closes those slots, and calls `reuse` only when the device has
  finished or has confirmed that it stopped.  MM4.3, MM4.5, MM6.1 and the firmware plan's
  rule for a guest's reset follow it.  No code does this yet.
- Decision D25: a manager that restarts rebuilds its block trees from what the kernel says of
  its untypeds, and the VMs keep running (memory plan §4.8, MM6.5).  It needs Cada's checked
  `from_blocks` (Y9) and a seLe4n call that reads an untyped (X17), which nobody has planned.
  A small supervisor, separate from the initialiser, starts the manager again.
  Two more needs from Cada: the pool's name in the core (Y10) and sizes as `const` functions (Y11).

## v0.1.40 — The guest firmware lean-boot is pinned, and planned for (WS-VM)

- Decision D24: a guest boots a distribution's own disk image through lean-boot, UEFI
  firmware that runs inside the guest.  It is guest code, loaded as a file, and none of it is
  linked.
- `firmware/lean-boot.json` pins lean-boot's commit `c4baabf` (0.9.0) and its image's
  SHA-256.  `scripts/check_guest_firmware.py` checks in Tier 0 that the commit states that hash.  In
  Tier 3 it builds the image from that commit, compares the hash, and loads the
  image with `odo-kernel-loader` into a guest of 8 MiB.  Six planted faults show that the
  pin and the dependency gate fail when they should.
- The new guest firmware plan checks each gap that lean-boot's platform contract lists
  against Odo's code and gives the fix, with its effect on specifications and proofs.
  Rows VM12.8, VM12.10, VM15.4, VM15.5, VM16.3, VM16.7, VM16.11 and VM21.1 take
  them up, and VM16.14 and VM16.15 are new: the firmware, then three distributions.
- Found on the way: Debian 13's and Fedora 45's kernels are built without support for the
  restricted pool; turning off a single virtio queue is not told to its backend; a guest's RAM may
  end past the 39 bits of D6; and seLe4n gives a program no way to clean memory to the point of
  coherency (X16).

## v0.1.39 — Gzip kernels are unpacked into guest RAM (WS-VM VM12.8)

- `odo-kernel-loader`: `load` hashes a kernel's file, unpacks it straight into guest RAM if
  it is a gzip member or copies it if it is a plain `Image`, and says where the kernel, its
  initial file system and its device tree go.  It has no `unsafe` and allocates nothing.
- `Odo.Spec.KernelLoad` states what it does.  Five results are proved of a Lean form of its
  steps, from Lean-gz's own theorem: the right bytes, a good layout, confinement to the
  region and the work area, the frame around the kernel, and bounded work.  The Rust matches
  that form by review and by replay.
- 229 whole files are replayed on the host and on the emulated Cortex-A76, with guard bytes
  around all that may be written: plain and gzip kernels, exact fits, and damaged, cut and
  lengthened files.  8 planted faults cover the loader's own checks.
- The first 64 bytes of a gzip kernel are unpacked into 65,600 bytes of room.  With less, the
  decoder refuses files that are good, because it writes a match or a stored block whole or
  not at all; `peek_agrees` proves that this is enough.  The work area is 90,624 bytes.
- The bare-metal test program turns the MMU on, which the decoder's unaligned loads need.
- The plan: T8 and VM18.4 now say that Odo hashes the kernel's file and that guest memory
  holds what it unpacks to, with what the loader must keep others from writing.  VM18.5
  unpacks again at each reset.  Two debt rows: the component that calls the loader, and how
  it gets a slice of guest RAM.

## v0.1.38 — Grants count the objects that dividing memory costs (WS-MM MM2, MM4.2)

- Cada is pinned at `5e29631` (v0.11.0), for Cargo and Lake.  The pool theorems Odo
  restates name the pool's last generation now, as Cada's do.
- `Odo.Spec.Grant` counted the objects carved from a granted block, and not the two that
  every split makes, so the kernel could have refused a step of an admitted demand for
  want of an id or a slot.  Each block of a domain's memory now has one of each, and
  `ask` sets aside two for every split its demand can need, by Cada's `splits`
  (`split_has_room`, `ask_accepts_iff_tidy`, `splitsFor_runs`).
- `tidy` names the merges to make while nothing is waiting.  With them, returning
  everything gives a domain the very reserve it started with (`returnAll_restores`).
- `odo-pool` and `odo_rt::slots` hand out runs of consecutive slots, all or none, over
  Cada's `take_run`.  The example `pooling` takes them on the target.
- Cada's `start_in` is not used: the memory plan (§4.2) says why a pool keeps its name in a
  word of its own.
- A new outside need, Y8: a theorem for Cada's `most_divided`.

## v0.1.36 — Lean-gz's gzip decoder is a dependency (WS-VM VM12.8)

- Decision D23: Lean-gz's proved gzip decoder is a first-party dependency, pinned to one
  commit as Cada is.  An arm64 kernel usually comes as `Image.gz` and cannot unpack itself.
- `lakefile.toml` and `rust/Cargo.toml` name Lean-gz's `e53c639` (v0.7.0).  The dependency
  gate accepts the crate `lean-gz` and the Lake package `LeanGz` at that commit and no
  other.  Lean-gz's other crates stay refused.
- `tests/TheoremSurface.lean` restates what Odo relies on: the bytes and the answer are the
  specification's, every access is inside the memory given, bytes past the end stay as they
  were, and the work is bounded.  The axiom audit covers the library.
- The module audit lets a specification import only what Lean-gz specifies, and refuses its
  code and proofs there.
- 14 planted faults show that these gates fail when they should.
- No Rust crate uses the decoder yet, so `rust/Cargo.lock` does not name it.  The next pull
  request adds the crate that unpacks a guest's kernel.

## v0.1.35 — The emulated board's virtualisation is tested (WS-VM VM4)

- rpi5_machine's bare-metal suite now covers what Odo's kernel phases rely on: stage-2
  aborts, VMIDs, a guest's timers, the trap controls, virtual interrupts and the host
  extensions (VM4.2 to VM4.6, and VM4.1 on `raspi5b`).  It found no fault in the board.
- VM4.6's row lists the trap bits, and says which ones this CPU cannot show.
- Two debt rows: VM4.1's test on QEMU's `virt` board, and seLe4n's plan to set
  `MDCR_EL2.HPMN` to 0, which this CPU leaves unpredictable.

## v0.1.34 — Slot pools over Cada's proved core (WS-MM MM4.1, MM4.2)

- `odo-pool`: a fixed number of slots in memory given at the start.  A held slot is a
  value that cannot be copied or given back twice.  Its name outside the component is a
  ticket, which is refused once the slot is given back, in any other pool, and after the
  component restarts.
- `odo_rt::slots` stands on it, and its own list of free slots is gone.  A slot table
  takes its memory and its capacity when it starts, and a slot of another table is
  refused by its table's name, not by its address.
- The first of Cada's cores is linked into Odo.  `odo-rt`'s new example `pooling` runs it
  on the target (Tier 3), and a planted fault checks the restart rule.
- The slot table's tests no longer run in Miri: they call the linked core now, and the
  module has no `unsafe` code.

## v0.1.33 — Each core has its own sum of budgets

- The manifest requires the budgets on each core to fit in that core.  It required all
  budgets together to fit in one core, so a system could use a quarter of a Raspberry
  Pi 5.  This closes the registered debt.
- `Odo.Spec.Manifest.Manifest.WellFormed.admitted` states the rule for every core and
  replaces `core_admitted`.  The theorem that the validator accepts exactly the
  well-formed manifests is proved again for it.
- The validator still carries one word: it now has 16 bits for each core.  The proof
  covers that no core's sum can run into its neighbour's.
- The vectors have each core almost full in turn, and the example of a whole manifest
  uses more than one core's time.

## v0.1.32 — Lean 4.37.1, with seLe4n v0.37.190 and Cada v0.8.1

- Odo, seLe4n and Cada all build with Lean 4.37.1.  Both pins move: seLe4n from
  `e7aa16e` (v0.37.75) to `7658450` (v0.37.190), and Cada from `9b0eec2` (v0.8.0) to
  `d1a72bf` (v0.8.1).
- The proofs use the names Lean 4.37.1 has, and no option that brings back the old
  behaviour.  No core's meaning changes, and every vector still agrees.
- The compiled cores cost between 37 instructions less and 5 more per call than before.
  `docs/spec/ODO_SPEC.md` states the new figures.
- seLe4n no longer adds up the budgets of a core.  `Odo.System.budgeted_admitted` replaces
  `share_eq_kernel`: the kernel takes every budget the manifest accepts.  That budgets
  fit together is now the manifest's own rule, unchanged and still stricter than it has
  to be (`docs/REGISTERED_DEBT.md`).
- The axiom audit reads the axioms that Lean records with each compiled module, because
  the function it called is gone.

## v0.1.31 — When a device and its driver tell each other (WS-VM VM15.3)

- `Odo.Core.Virtqueue` and `odo-core-virtqueue`: whether to interrupt the driver after a
  batch of chains is given back (`signal`), and how a device asks to be woken before it
  sleeps (`listen`), with `VIRTIO_F_EVENT_IDX` and without it.
- `Odo.Spec.Virtqueue.signal_iff`: an interrupt is sent exactly when the chain the driver
  named is among those given back since the device last asked, however many they are.
  `listen_hears`: a device that asked to be woken, and then saw no chain waiting, is told
  of the next one by a driver that follows the standard.
- `Odo.Refinement.Virtqueue.signal_eq_spec`: the linked core's answer is the
  specification's.  The queue's vectors are now 32,486 words and 6,113 lines of whole
  runs.
- `Virtqueue::new` takes the features the driver agreed to.

## v0.1.30 — Proofs ready for Lean 4.37.1

- seLe4n is moving from Lean 4.28.0 to 4.37.1, and Odo moves with it.  Six modules'
  proofs are written in forms that both versions accept: `Odo.Spec.{GrantReturn, Manifest}` and
  `Odo.Refinement.{Delivery, DistributorBits, DistributorRegisters, Sha256}`.  No code
  that runs changes, and no specification.
- Two checks that Lean's kernel evaluates (`register_near`, and one in
  `DistributorRegisters`) are stated with `List.all`, because the newer kernel runs
  out of memory on the decision of a bounded `∀` over them.
- `docs/REGISTERED_DEBT.md`: what the move itself still needs.

## v0.1.29 — Buffers from a virtio queue (WS-VM VM15.2, VM15.8)

- `Odo.Core.Virtqueue` and `odo-core-virtqueue`: how a device takes chains of buffers
  from a split queue and gives them back.  The guest can rewrite the queue at any moment,
  so each word is read once and what was read is what is checked and used.
- `Odo.Refinement.Virtqueue`: `take_eq_spec`, `walk_eq_spec` and `give_eq_spec` prove the
  answers to be the specification's, whatever each read returned.  `walk_bounded`: a walk
  reads no more descriptors than the queue has.
- 17,351 word vectors and 4,004 lines of whole runs, whose memory answers every read
  afresh, are replayed on the host and on the target.  Checking a descriptor costs 17
  instructions.  A planted walker that reads a descriptor twice is caught.
- `Odo.Spec.Virtqueue`: the rings (`take`, `give`), and a queue whose driver published
  more chains than it holds is refused.

## v0.1.28 — A virtio device's registers (WS-VM VM15.1)

- `Odo.Core.VirtioTransport` and `odo-core-virtio-transport`: the window of registers
  through which a guest's driver finds a device, agrees features with it and gives it
  queues.
- `Odo.Refinement.VirtioTransport`: `transport_eq_spec` proves every effect, register
  and queue to be the specification's after any run of a driver's writes and the
  device's own events.  `enabled_is_valid`: a queue the core calls enabled has a size
  within its limit and lies in the guest's RAM.
- 79,135 word vectors and 39,492 lines of whole runs are replayed on the host and on
  the target, where a read costs at most 36 instructions.
- `Odo.Spec.VirtioTransport`: the configuration's generation is the 32-bit number its
  register shows, and a queue's three areas have a name, `Queue.areas`.

## v0.1.27 — Which interrupt a processor is offered, and its physical timer (WS-VM VM13.2, VM13.4)

- `Odo.Core.Distributor` and `odo-core-distributor` choose the interrupt a processor
  is offered next, and say when an offer it has not acknowledged is taken back.  The
  kernel's half, which puts offers in list registers, waits for the monitor.
- `Odo.Refinement.Delivery`: `delivery_eq_spec` proves both to be the
  specification's answers after any run of writes and events, whatever the processor
  holds.  `Odo.Spec.Delivery.lowered_is_withdrawn` states that a level-sensitive
  interrupt whose line drops before it is acknowledged is taken back.
- 94,172 word vectors and 18,344 lines of whole runs are replayed on the host and on
  the target, where choosing among 256 interrupts costs 495 instructions.  A budget
  now holds it to 640.
- `Odo.Core.Timer`, `Odo.Refinement.Timer` and `odo-core-timer`: the physical timer
  a guest's processor sees, which the monitor emulates.  `timer_eq_spec` proves its
  registers, interrupt line and deadline over any run of writes.
- `deadline_correct`: the linked core's line is up at the deadline it gives and at no
  tick before.  Waking the processor then waits for the kernel's deadline (VM9.6).
- 11,092 word vectors and 6,086 lines of whole runs are replayed on the host and on
  the target, where a read costs 13 instructions.
- The specification's vectors are kept until their Lean inputs change, by Lake's own
  record of them.  Every build made them again, and so did each of the gates' tests,
  which ran out of their 30 minutes on GitHub.

## v0.1.26 — The memory plan uses Cada's new calls

- The plan names each new call in the row that will use it: `release_all` when a
  backend's client VM goes away (MM4.3), `fits` for admission at run time (MM6.3) and
  `plan_merge` for joining returned memory between VMs (MM6.4).
- §4.6 lists what each asks of its caller and the row that keeps it.  None of the
  three may be called on a guest exit or an I/O path, and MM4.5's gate now covers
  the pool's `release_all`.

## v0.1.25 — A demand is refused only when it has to be

- `ask_accepts_iff` now speaks of every reserve with no demand waiting, also one with
  blocks already granted: `ask` admits a demand exactly when its ids and slots are left
  and some arrangement of its blocks is free.  It rests on Cada's `fits_ok_iff`, and
  removes the limit v0.1.21 named.
- The earlier theorem, for a reserve with nothing granted, is
  `ask_accepts_iff_counted`: there the arrangement is a count of bytes.

## v0.1.24 — Cada v0.8.0

- The pin moves from Cada's `fc3292a` to `9b0eec2` for Cargo and Lake.  Every theorem
  Odo cited is still there and no weaker: `tests/TheoremSurface.lean` keeps each
  statement as it was.
- That file also pins Cada's new theorems: `fits` says exactly whether a list of
  blocks can be granted now, a merge named in idle time can be made and loses
  nothing, and emptying a pool ends every handle issued before.
- Nothing in Odo uses the new calls yet.

## v0.1.22 — Granted blocks are disjoint untypeds (WS-MM MM2.6)

- `Odo.System.Grant`: `grantedUntypeds_disjoint` joins Cada's theorem that live
  blocks share no byte to seLe4n's record of an untyped region.  After any calls by
  any domains, untypeds that cover two granted blocks have disjoint regions, in the
  form of the kernel's own `untypedRegionsDisjoint`.
- `runningUntypeds_disjoint` and `treeUntypeds_disjoint` say the same of the blocks
  in the memory of Cada's compiled trees.
- That a running kernel's untypeds cover the granted blocks is a premise until the
  boot plan proves it (MM3.4).
- The memory plan records that MM2.5, the demand of a VM, needs the kernel's vCPU
  and stage-2 objects, which the pinned seLe4n does not have.

## v0.1.21 — Memory grants, specified and proved (WS-MM MM2.2 to MM2.4)

- `Odo.Spec.Grant`: which domain owns which physical block.  Each domain's reserve
  holds one of Cada's block trees, a count of object ids and a count of slots, and
  every change to memory is one kernel call that may be refused.
- `Odo.Spec.GrantSafety`: `grants_disjoint`, `reserve_conserved`,
  `grantResult_local`, `abort_unchanged`, and that an admitted demand can always be
  finished.
- `Odo.Spec.GrantReturn`: `regrant_after_reset` and `returnAll_restores`, and
  `ask_accepts_iff`, which says exactly which demands a reserve with nothing
  granted admits.
- `Odo.Refinement.Grant`: `tree_runs`, that Cada's compiled tree can hold every
  state a reserve's memory reaches.
- `tests/GrantExamples.lean` runs the specification, with every refusal it can give.

## v0.1.20 — Cada's theorems are pinned (WS-MM MM2.1)

- `lakefile.toml` requires Cada at the commit the dependency gate names, and the
  gate now fails if it is missing.
- `tests/TheoremSurface.lean` restates the 42 theorems Odo cites of Cada's block
  tree, slot pool and region heap, about their specifications and about the code
  that runs.  A commit of Cada that weakens one fails Odo's build, which a planted
  weakening shows.
- `tests/AxiomAudit.lean` covers Cada's library as well as Odo's: 5,898 of its
  declarations rest on Lean's three standard axioms and no other.  It now visits
  each constant once, so the longer audit takes three seconds.
- The pre-commit hook works in a Git worktree: Git's variables for the hook no longer
  reach the Git calls Lake makes in a dependency's checkout.

## v0.1.19 — The memory plan names Cada

- The plans and decisions say Cada where they said Topomalloc, and the memory plan
  stands on Cada's `fc3292a` in place of Topomalloc's `d833117`.
- The memory plan's §6 names what Cada delivered for each need (Y1 to Y4 and Y7).
- Its new §4.6 lists what Cada asks of its caller, and the row that keeps each rule.

## v0.1.18 — The dependency gate accepts Cada's cores (WS-MM MM1.3)

- `scripts/check_dependency_policy.py` accepts `cada-pool`, `cada-tree`,
  `cada-heap` and the Lean package `Cada`, from Cada's repository at commit
  `fc3292a` and no other.  Cada is the new name of Topomalloc (D19).
- It still refuses everything else, now with a planted case for each way around
  it: Cada's other crates, another commit, two commits, a branch, another
  repository, a dependency a core would bring, and a Lake package that another
  package brings.
- It also reads what each crate declares, because Cargo leaves out of the graph it
  resolves a dependency whose feature is off, and one that has no library.
- `tests/ModuleAudit.lean` names the libraries an `Odo` module may import.  Lake
  fetches Cada's whole package, and only its library `Cada` is for Odo.
- Nothing in Odo depends on Cada yet.

## v0.1.17 — The interrupt distributor's core (WS-VM VM13.1)

- `Odo.Core.Distributor` and `odo-core-distributor`: the state of a guest's
  interrupts, in an array of banks fixed at start.  A bank holds 32 interrupts in
  13 words, so an access changes one word.
- `Odo.Refinement.Distributor`: `distributor_eq_spec` proves that after any run of
  writes, interrupts raised, acknowledgements and deactivations the memory stands
  for the specification's distributor, and every read answers as it does.
- 58,268 word vectors and 14,988 lines of whole runs are replayed on the host and on
  the target, where a write that changes four interrupts costs 43 instructions.

## v0.1.16 — The guest's device tree (WS-VM VM12.9)

- `Odo.Spec.DeviceTree`: the flattened device tree's binary format, with a reader.
  `read_write` proves that the reader gets back any tree that was written.
- `Odo.Spec.Board`: the board every guest runs on, as its device tree describes
  it.  It has RAM, processors and power calls so far; each device joins it with
  the code that emulates it.
- `Odo.Core.DeviceTree`, `Odo.Refinement.DeviceTree` and `odo-core-device-tree`:
  the core that writes the tree, one word at a time and with nothing kept between
  two.  `words_eq` proves every word for every guest.
- 11,816 word vectors and 149 whole trees are replayed on the host and on the
  target, where a word of the strings costs 52 instructions.
- Tier 3 checks three trees against Linux's bindings, with the validator
  rpi5_machine uses.  It comes from PyPI, each file held to a hash, and is no part
  of what is built.

## v0.1.15 — Tighter use of Rust and Lean

- The specification's answers about whole program files, boot bundles, guests
  making power calls and kernel placements are replayed through the Rust around
  each core, on the host and on the target.  Before, only the core's single calls
  were.  All 35,574 agree.
- A core's linked functions are private to its Rust face.  `odo-core-image`, which
  replays vectors against them, includes their declarations itself.
- `odo_rt::events` reads message words with seLe4n's `MessageInfo`, takes the reply
  object as a type of its own, and does not compile with an endpoint capability
  that lacks the right it needs.
- Tier 2 runs the runtime's shared-memory and slot tests in Miri, which stops at
  undefined behavior.  It found none.
- The threat model now says that the Rust around a core is tested and not proved.

## v0.1.14 — Power calls and kernel placement (WS-VM VM12.7, VM12.8, VM14.3)

- `Odo.Core.Power`, `Odo.Refinement.Power` and `odo-core-power`: the calls that
  start and stop a guest's processors, and the guest itself.  One core serves
  guests of 1 to 32 processors, so VM14.3's core comes with VM12.7's.
  `step_eq_spec` covers every call in every state.
- `Odo.Spec.KernelImage`, `Odo.Core.KernelImage`, `Odo.Refinement.KernelImage` and
  `odo-core-kernel-image`: where an arm64 `Image`, its initial file system and its
  device tree go in guest RAM.  Every layout is proved to meet Linux's boot
  protocol.
- 18,352 power vectors and 12,814 placement vectors are replayed on the host and on
  the target.  There a call that asks for a feature costs 53 instructions, and
  placing a kernel 21.

## v0.1.13 — Exceptions and trapped registers (WS-VM VM12.5, VM12.6)

- `Odo.Spec.Exception`, `Odo.Core.Exception`, `Odo.Refinement.Exception` and
  `odo-core-exception`: what a guest's registers hold after the monitor hands it
  an exception, as if the processor had raised it.  It covers undefined
  instructions, refused memory accesses and the guest's own debug exceptions
  (D22).
- `Odo.Core.SystemRegister`, `Odo.Refinement.SystemRegister` and
  `odo-core-system-register`: how every trapped system register is answered, and
  what an identification register shows.  Both are proved for every input.
- 7,074 exception vectors and 7,606 register vectors are replayed on the host and
  on the target.  There the syndrome of a refused access costs 20 instructions,
  and classifying an undefined register 60.

## v0.1.12 — The monitor's first two cores (WS-VM VM12.1 to VM12.3)

- `odo_core_decode::exit`: what every exit was, who answers it and how far to
  move the program counter.  `exit_eq_spec` covers every syndrome.
- `Odo.Core.MemoryMap`, `Odo.Refinement.MemoryMap` and `odo-core-memory-map`: the
  guest's address map as a sorted table, which is also the device bus.  A
  guest's access or buffer is accepted exactly when the specification accepts
  it (`access_eq_spec`, `buffer_eq_spec`), after at most 16 probes.
- 1,024 exits, 14,645 map steps and 5,813 lines of whole maps are replayed on the
  host and on the target.  Reading a data abort costs 153 instructions there, and
  finding a device among 16 costs 173.
- Every name and code of `OdoError` is now compared across the two languages,
  which closes a registered debt.
- The plan lets the cores of VM12 to VM15 be written ahead of their phases, and
  registers two needs from seLe4n: a call that sets a thread's registers (X13)
  and labels for a manifest's domains (X14).  VM11.4 waits for both.

## v0.1.11 — SHA-256 as a proved core (WS-VM VM11.9)

- `Odo.Spec.Sha256`: the hash function of FIPS 180-4.  Its constants are proved
  to be the cube and square roots the standard defines, and it gives the hashes
  NIST publishes.
- `Odo.Core.Sha256`, `Odo.Refinement.Sha256` and `odo-core-sha256`: the core.
  `sha256_eq_spec` covers every message the standard allows.
- 10,808 steps and 257 whole messages are replayed on the host and on the target,
  where hashing costs 75 instructions a byte (budget 80).
- The hash `scripts/make_manifest.py` writes is checked against the core's.

## v0.1.10 — The manifest and its validator (WS-VM VM11.1 to VM11.3, VM11.10)

- `Odo.Spec.Manifest`: the description of a whole system, its binary layout, the
  25 reasons to refuse one, and `policyOf`, the authority each program is meant
  to have.  A program is given nothing that carries information where its domain
  declares no flow.
- `Odo.Core.Manifest`, `Odo.Refinement.Manifest` and `odo-core-manifest`: the
  validator.  It accepts exactly the well-formed manifests.
- `Odo.System.Manifest`: the manifest's flows, budget costs, cores and
  priorities are seLe4n's own.
- `scripts/make_manifest.py` compiles the source form, shown in
  `examples/two_guests.toml`.
- 39,775 rows and 4,205 whole manifests are replayed on the host and on the
  target.  One manifest is refused for each of the 25 reasons.
- Registered as debt: nothing checks what a manifest says about which devices
  master the bus.

## v0.1.9 — Messages seLe4n delivers (WS-VM VM10.3)

- **Fixes v0.1.8's message format**, which named a message's kind in the kernel's
  label.  seLe4n delivers 0 in place of a program's label, so on the kernel every
  message would have been refused.  The kind is now in the first word, and every
  message is four words.
- `Odo.System.delivered_frame`: seLe4n's own definitions deliver a message as it
  was sent.  `Odo.System` now builds 85 of seLe4n's modules.
- The host tests' stand-in for the kernel now drops the label too.
- v0.1.0 is recorded by its commit hash, in its entry below.
- Two needs from seLe4n are registered: more than two mutually isolated
  security labels (X10), and budgets admitted per core (X11).
- **Guest debug exceptions stay in the guest** (decision D22).  A guest kernel's
  `BRK` goes straight to it, and only a VM whose manifest asks to be debugged
  from outside exits for one.  `Odo.Spec.Exit.kindOf` takes that choice.  What
  the kernel must do is registered as X12.

## v0.1.8 — Messages, the event loop and tracing (WS-VM VM10.3, VM10.4, VM10.9)

- `Odo.Spec.Message`, `Odo.Core.Message`, `Odo.Refinement.Message` and
  `odo-core-message`: what Odo's programs say to each other.  A receiver gets
  the message that was sent (`message_roundTrip`) and accepts nothing else
  (`decode_canonical`).  Accepting one costs 19 instructions.
- `odo_rt::events`: a server waits for calls and signals in one system call and
  tells them apart by the badge.  Its documentation says how a server becomes
  passive without a race.
- `odo_rt::trace`: a component sends records of numbers, and the console writes
  them as lines of digits, so no sender can write a control sequence.
- `scripts/check_component_formatting.py`: no example component has text
  formatting code.
- VM10.4 and VM10.9 stay open: no component has run on seLe4n yet (X2).

## v0.1.7 — Program files and the boot bundle (WS-VM VM10.6, VM10.7)

- `Odo.Spec.Elf`, `Odo.Core.Elf`, `Odo.Refinement.Elf` and `odo-core-elf`: which
  program files Odo loads.  Accepted segments are in the file, share no page and
  are never both writable and executable.
- `Odo.Spec.Bundle`, `Odo.Core.Bundle`, `Odo.Refinement.Bundle` and
  `odo-core-bundle`: the one file Odo starts from.  `scripts/make_bundle.py`
  writes it.
- Both cores take words and are called once per record, so they read no memory
  and allocate nothing.  An accepted segment costs 39 instructions and an
  accepted item 20.
- `rust/core-build` is the build script every core's Rust face shares.

## v0.1.6 — The runtime begins (WS-VM VM10.1, VM10.2, VM10.5)

- `odo-rt`: what a component links to run as a seLe4n user program.
  - `entry!` declares its main function and stack.  The stack is the lowest
    thing in the image, so overrunning it faults.
  - A component that returns or panics executes a breakpoint, which seLe4n
    delivers to its fault handler; the number says which it was.
  - `SlotTable` hands out empty capability slots of one object kind.
  - `SharedRegion` is the one way to memory another domain can write.
- Odo's Rust now uses seLe4n's user crates, at the commit Lake pins.
- `scripts/check_unsafe_census.py` holds `unsafe` and volatile accesses to
  named files, from the compiler's reports; `scripts/check_component_stops.py`
  runs three small components under QEMU's user emulator (`qemu-user`).

## v0.1.5 — Interrupts, system registers and virtio (WS-VM VM3.3, VM3.4, VM3.7 to VM3.10)

- `Odo.Spec.Distributor`, `Odo.Spec.Delivery`: the GICv2 distributor's register
  machine, and which interrupt a processor is offered next.
- `Odo.Spec.SystemRegister`: the answer to every trapped encoding, and the
  fields an identification register shows.  Unlisted fields read zero.
- `Odo.Spec.VirtioTransport`, `Odo.Spec.Virtqueue`, `Odo.Spec.VirtioDevice`: the
  virtio-mmio registers, the split queue over memory that may change between
  any two reads, and five devices' formats.
- `Odo.Spec.Lanes`: registers made of equal fields.
- This completes VM3.

## v0.1.4 — Exits, address map, timer and power calls (WS-VM VM3.1, VM3.2, VM3.5, VM3.6)

- `Odo.Spec.Exit`: every exception class to an exit kind, who answers it, and
  how far the program counter moves.  A guest's `BRK` exits, because the
  kernel's fixed configuration routes debug exceptions to EL2.
- `Odo.Spec.MemoryMap`: regions with a use; an access or a buffer resolves to
  the one region that holds all of it, or is refused.
- `Odo.Spec.Timer`: the timer's registers, line and deadline, right across a
  counter wrap.
- `Odo.Spec.Power`: PSCI 1.1 and SMCCC 1.1 as a total state machine.
- `tests/ArchitectureExamples.lean`: worked answers the specifications must give.

## v0.1.3 — The first proved core, linked and measured (WS-VM VM2, WS-MM MM1.2)

- `Odo.Spec.Decode`, `Odo.Core.Decode`, `Odo.Refinement.Decode`: the decoder of
  a guest's data-abort syndrome.  `decode_eq_spec` covers all 2^64 inputs.
- `odo-core-decode` links the compiled core into Rust.  The core is linked
  alone first, so one that needs Lean's runtime, and with it an allocator, does
  not build.  It therefore does not wait for seLe4n's runtime crate (X6).
- `odo-core-image` replays 4,672 of the specification's vectors on the host and
  on a bare-metal Cortex-A76 under QEMU, and holds a call to a budget: 44.0
  instructions, against 34.8 written directly in Rust.  Decision D2 stands.
- `odo-untrusted`: `Untrusted<T>`, which shell code can move and cannot read.
- `scripts/check_no_allocation.py`: no library or program refers to Rust's
  allocator.
- The Rust build now needs the Lean toolchain, and Tier 3 needs QEMU.

## v0.1.2 — One isolation theorem, down to the kernel (WS-VM plan)

- Decision D21: VM isolation (T6) is one theorem over seLe4n's own state,
  steps and observation, and its proof applies seLe4n's theorems directly.
  Odo restates no kernel type and assumes no kernel property.
- The allocator is in that theorem: Topomalloc's theorems enter through the
  grants (memory plan §4.5, new row MM2.6), and need Y7 says what form they
  must have.
- WS-VM: the new row VM11.11 proves it for native subjects first; VM20.2
  extends it to guests.
- New outside need X9: seLe4n's trace theorem covers steps an observer cannot
  see, and T6 also needs the observer's own steps.

## v0.1.1 — The memory plan (WS-MM MM1.1)

- `docs/planning/ODO_MEMORY_PLAN.md`: grants made at boot, VM create and VM
  destroy; fixed-capacity slot pools on the data path; an optional region heap
  per component for setup and control work.  Seven phases, with their needs
  from Topomalloc and seLe4n.
- Decisions D18 (allocation), D19 (Topomalloc's proved cores as a first-party
  dependency) and D20 (2 MiB guest RAM blocks before the first guest).
- "No allocation in the VMM" becomes "no allocation on a guest exit or an I/O
  path", with no global allocator.
- WS-VM: rows VM6.11 to VM6.13 bring 2 MiB frames forward from VM19.2, because
  4 KiB frames cap all guests together below 256 MiB.
- The naming gate refuses the new plan's codes too.

## v0.1.0 — Project foundations (WS-VM VM1)

**Release commit:** `8fe2600557bacfa624e89cc4a3b59249499395ec`, the merge of
pull request 5 into `main`.  As with Odo's own pin of seLe4n, the commit hash
names the release.  There is no `v0.1.0` tag; a signed one may follow once the
maintainer has a signing key.

- The WS-VM plan, the seventeen owner decisions, the threat model, the debt
  register and the contributor rules.
- Lean project (`lakefile.toml`, Lean 4.28.0): `autoImplicit` off,
  `warningAsError` and the missing-docs linter on; seLe4n as the only Lake
  dependency, pinned by commit and used only by the `OdoSystem` library.
- `Odo.Prelude`: typed identifiers, guest addresses and errors.  `Odo.System`:
  the shape of one VM's authority, and `vcpuThread?_injective`.
- Audits that run in the build: axioms (no `sorry`, `axiom` or
  `native_decide`), the import graph, and the statement of every theorem the
  claim index cites.
- Rust workspace (Rust 1.94.1, `aarch64-unknown-none-softfloat`) with no
  third-party crates and no `unsafe`: `odo-types`.
- Gates for version sync, dependencies, naming, shellcheck, rustfmt and
  clippy; tiered scripts; a pre-commit hook; `scripts/test_gates.py`, which
  shows each of Odo's own gates failing on a planted violation.
- CI with one job per lane, SHA-pinned actions and a read-only token.  Lean
  and elan are installed from archives pinned by SHA-256.
- `Odo.Spec.GuestMem`: the specification of the guest-physical memory map,
  with `insert_preserves_disjoint` and `Disjoint.address_unique`.
