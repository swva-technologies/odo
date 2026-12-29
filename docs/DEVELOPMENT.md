# Developing Odo

The rules are in [`CLAUDE.md`](../CLAUDE.md); this is the how-to.

## 1. Setup

```bash
./scripts/setup_env.sh
```

Installs elan and the Lean toolchain in `lean-toolchain` from GitHub release
archives (Linux x86_64 and aarch64; each verified by SHA-256 before use, so
bumping the toolchain means updating the hashes in the script; needs `curl`
and `unzip`), checks that `rustup` is present (the Rust toolchain,
components and `aarch64-unknown-none-softfloat` come from
`rust/rust-toolchain.toml` on first use), and installs the git hooks
(`core.hooksPath = scripts/git-hooks`).  The first `lake build` clones seLe4n
into `.lake/packages/`.

## 2. Tiers

| Script | Tiers | Contents |
|---|---|---|
| `test_tier0_hygiene.sh` | 0 | version sync, dependency policy, guest firmware pin, file names, shellcheck, rustfmt |
| `test_tier1_build.sh` | 1 | `lake build`, `OdoSystem`, axiom audit, theorem surface, import graph, cargo build, clippy, identifier names |
| `test_tier2_tests.sh` | 2 | `cargo test`, the runtime's memory code in Miri, `test_gates.py` |
| `test_tier3_target.sh` | 3 | aarch64 release build, target clippy, no allocator in the symbol tables, the linked cores run under QEMU, a guest under the monitor on the test bench, a hostile one judged by the specifications, how the example components stop and that they have no formatting code, guests' device trees against Linux's bindings, the guest firmware built and loaded, three distributions booted from their own disk images, with a login to each |
| `test_fast.sh` | 0–1 | |
| `test_smoke.sh` | 0–2 | minimum before a PR |
| `test_full.sh` | 0–3 | after any `rust/` or proof change |

Every script accepts `--continue` to run past failures and `--lane hygiene`,
`--lane lean`, `--lane rust` or `--lane emulator` to run one lane; CI runs one job per lane.
`emulator` has the planted faults that take QEMU to find.

`scripts/test_gates.py [lane]` plants a violation for each gate in a copy of
the tree and requires the gate to report it.  A new gate gets a case in its
`CASES` table.

## 3. Adding a component

Each thing that is specified has a directory, a unit, under `Odo/`.  A unit that needs
seLe4n's model is under `Odo/System/`.

| File | Holds | May import, of Odo |
|---|---|---|
| `Spec.lean` | types, readable definitions, statements | `Spec` |
| `Impl.lean` | the core: the code that runs | `Spec`, `Impl`, `Refinement` |
| `Refinement.lean` | the proof that the core is the specification, and its lemmas | `Spec`, `Impl`, `Refinement` |
| `Theorems.lean` | everything else that is proved | anything |

- Every file may import `Odo.Prelude`.  Of Cada, Lean-gz and Lean-sha256, a `Spec` may import only
  their specifications: the `Spec` files of Cada's and Lean-gz's units, and a `Spec` file of `LeanSha256`.
- Write only the files that have something in them.  `Odo/Lanes/` has no core.
- A specification stays runnable, because it prints the test vectors.  A definition in
  `Refinement` or `Theorems` is `noncomputable`, so that nothing there is compiled.
- A lemma that both a refinement and a theorem need goes in `Refinement`, and is not
  `private`.
- A file past about 2,000 lines becomes a directory of the same name, and the plain file
  only imports its parts.  `Odo/Distributor/Refinement/` is one.
- Namespaces are split by role, not by unit: `Odo/Timer/Impl.lean` declares
  `Odo.Core.Timer`.

`tests/ModuleAudit.lean` checks where a file stands and what it imports, and
`tests/CompiledCode.lean` that all that ships is in `Impl.lean`, and that nothing else runs in
its place (`implemented_by`, `extern`).  To add a component:

1. `Odo/Foo/Spec.lean`: the types and definitions that say what the component
   does.  `Odo/Foo/Theorems.lean`: its invariants, with proofs.  Import both
   from `Odo.lean`, as every module.
2. Add the claim to `docs/CLAIM_EVIDENCE_INDEX.md`, restate the theorems it
   cites in `tests/TheoremSurface.lean`, and add the component to
   `docs/spec/ODO_SPEC.md` §2.
3. The core, `Odo/Foo/Impl.lean`, its proof, `Odo/Foo/Refinement.lean`, and
   its Rust face, `rust/odo-core-foo`.  Follow `Odo/Decode/`, or `Odo/Elf/` for a core
   that is called once per record of a table: the core exports functions on
   machine words, and the face's build script names them to
   `rust/core-build/link.rs`, which compiles them, links them alone and
   declares them.  If the input is a guest's, add the face to `OPENERS` in
   `scripts/check_dependency_policy.py`.
4. `tests/FooVectors.lean`: chosen and pseudo-random inputs with the
   specification's answers.  Add it to `OdoAudit` in `lakefile.toml`, and add
   its replay and its instruction budget to `rust/odo-core-image`.  If the face
   calls the core more than once for an answer, add `tests/WholeFooVectors.lean`
   and replay it through the face (`rust/odo-core-image/src/faces.rs`).

Building the Rust workspace needs the Lean toolchain, because the faces' build
scripts run Lake.  Tier 3 needs `qemu-system-aarch64` (Debian and Ubuntu:
`qemu-system-arm`) and `qemu-aarch64` (`qemu-user`).  Tier 2 needs both
too, for the gates' own tests.  Tier 2 also installs, with `rustup`, the nightly
toolchain that `scripts/check_undefined_behavior.sh` pins, which has Miri.  Tier 3
downloads, the first time, the device tree validator and Linux's bindings, at the
versions `scripts/check_device_tree.py` pins; it needs Python 3.12 or later with
`venv`, a C compiler and Git.  One of its last steps builds the pinned guest firmware, which
takes some ten minutes the first time; the image is kept in `rust/target/guest-firmware`
and used again while it has the pinned hash.  The last step boots three distributions from their disk
images and needs `qemu-img` (Debian and Ubuntu: `qemu-utils`).

### Running a guest

```bash
(cd rust && cargo build --release --target aarch64-unknown-none-softfloat -p odo-bench)
./scripts/run_test_bench.sh
./scripts/run_linux_guest.py
./scripts/run_hostile_guest.py          # or with a seed and a number of steps
./scripts/run_shared_console.py
```

`odo-bench` stands in for the kernel at EL2 (decision D31), `odo-monitor` answers the guest's exits, and
`odo-bench-guest` checks what it finds.  A change to how the monitor answers an exit comes with a check in the
guest, and the check is shown to fail in `scripts/test_gates.py`.

`run_hostile_guest.py` starts two guests from `guests/hostile.toml`.  One attacks every device from two processors, and what it does depends only on
its seed and on time; the other must not notice.  The bench writes down what happened to the first (`odo-bench/src/trace.rs`), and
`tests/HostileJudge.lean` asks the specifications whether each answer is right.  It also fails if a kind of request that it names was never made.
A failure names the seed and the record.  `.github/workflows/hostile-guest.yml` does the same every night with new seeds and more steps.

`run_shared_console.py` is a person at one terminal who types to three guests from `guests/talking.toml`.  They answer what is typed (`odo-bench/src/talk.rs`), and try to
give the terminal orders, to speak for each other, to fill it, and to keep the person from leaving.  What the terminal was sent is in `rust/target/shared-console/terminal`.

`run_linux_guest.py` boots Linux in the same place: alone twice, and then two of them side by side.  The kernel and its drivers are Ubuntu 24.04's own packages, from Ubuntu's
archive of past days, pinned by their hashes in `guests/linux.json` (230 MB, fetched once), and `dpkg-deb` unpacks them.  `odo-bench-init` is the only program in that Linux.  It
checks memory, the clock, four processors, their timers and interrupts, a disk of 4 MiB, a console at which somebody types back what they read, random numbers, a screen, and a keyboard and a pointer that a script uses, and ends the machine.  Each of the two side by side has two processors, two parts of one disk, a system that both start from, and a window, and hears only
what is typed while its window has the focus.  They send each other a mebibyte each way over TCP, and frames under a false address, which must not arrive.  They do the same over a socket, and connections to the host and to a guest that is not there must be refused at once.  The bench holds every guest for three seconds now and then, whose own clock must not show it.  Once both are done, the second pets its watchdog for a while and
then crashes.  It takes nothing more, so the first is told that its stream to it is gone; the watchdog has it started again, and it finds its own parts of the disk as it left them, the system as it was, and is reached again.  The bench draws the windows and the bar, and checks each pixel.  What Linux printed is in
`rust/target/linux-guest`: `alone.log`, `beside.log` with `1|` and `2|` before the lines of the two, and `screen.png` with what was
on their screen near the end.  With `alone` or `beside` the script does only that part.

```bash
./scripts/check_guest_firmware.py build
./scripts/run_distribution.py
```

This boots Ubuntu 24.04, Debian 13 and Fedora 45: lean-boot starts the boot loader on the disk, and so on to a login prompt.  Then the script types at the terminal, chooses the guest with `1`, and types at its console.  It logs in,
asks for random numbers (not in Fedora, whose machine has none, as `guests/fedora.toml` explains) and the time, sets a UEFI variable and restarts the guest.  It looks for the variable, switches the guest off, starts the bench again on the same disk, and looks once more.  Ubuntu makes itself a boot option at its first start, and lean-boot starts it by that from then on.  The images are as their publishers ship them, but for one small partition that `scripts/seed_disk.py` adds.  After it comes 1 MiB of zeros, which is no part of the guest's disk: there its firmware keeps the variables.
Such an image has no user who can log in, and its own `cloud-init` makes one, `odo` with the password `odo`, from the files on that partition.  Each is started three times and takes about ten minutes, and with a name, as in `run_distribution.py debian`, the script boots only that one.  The images are pinned by their hashes in
`guests/distributions.json` (200, 430 and 600 MB, fetched once), the machines are described in `guests/ubuntu.toml` and its neighbors, and what each
printed is in `rust/target/distributions`, in `ubuntu.log` and so on, with what was on the console in `ubuntu.console`.  The bench reads and writes a copy of the image, a file on
the host.  Ubuntu's machine has `changes`: it never writes the image, so each of its three starts finds the disk as it was at first and only the variables are kept, and the script checks that the image is the same afterwards.  `common_pool = true` in a machine's description is for a kernel built without `CONFIG_DMA_RESTRICTED_POOL`, and only for a guest that starts with lean-boot.  If lean-boot is at fault, give its maintainer that log.  Do not work around it here.  When a publisher no longer has a pinned
image, move the pin to a newer one: the address and the hash.

## 4. Writing a component

A component is a binary crate that depends on `odo-rt`, declares its main
function with `odo_rt::entry!`, and has a build script that prints
`cargo::rustc-link-arg-bins=-Tcomponent.ld`.  `rust/odo-rt/examples/` holds the
smallest ones, and `serving.rs` there traces its start and then serves calls.

State whose size is fixed at the start goes in an `odo_pool::Pool`, or an
`odo_rt::slots::SlotTable` for capabilities.  `pooling.rs` in the examples uses both.
A component makes one `odo_pool::Life`, from the number of its start.  The array's length is
`odo_pool::words(SLOTS).unwrap()`, a constant that does not compile for a pool that cannot be.
A table made with `SlotTable::with_runs` also hands out consecutive slots, for a system
call that makes several objects; keep one that must always have a run for runs of one
length.

A server implements `odo_rt::events::Handler`.  Whoever creates it mints its
clients' badges with `Client::badge` and its signals' with `Signals::badge`, and
makes it passive in the three steps that module describes.

`scripts/make_bundle.py OUTPUT component=FILE …` packs built components into a
boot bundle.

`scripts/make_manifest.py SOURCE OUTPUT IMAGES` compiles a system's description;
`examples/two_guests.toml` shows the source form.  The test bench's guests are described in the same form in
`guests/`, and `scripts/bench_bundle.py` packs each of these with a manifest for every run.  The tool finds mistakes in the
source, and `odo_core_manifest::Manifest::new` decides whether the system is a
well-formed one.  Programs that call each other must be in one domain.
A region with `pictures = "red"` is where the window of machine `red` keeps its
pictures; the tool gives the screen's program its share of it.

## 5. Bumping seLe4n

Change `rev` under `[[require]]` in `lakefile.toml`, run
`lake update seLe4n`, and update the commit of the `sele4n-*` crates in
`rust/Cargo.toml`.  `scripts/check_dependency_policy.py` fails
until all of them agree.

Cada's allocators are pinned the same way (`lake update Cada`), to the one commit
`CADA_COMMIT` names in that script.  Read what changed in Cada's
`lean/CadaAudit/Surface.lean` before moving it.  `tests/TheoremSurface.lean` fails
if a theorem Odo cites is gone or weaker; report that to Cada, and do not weaken
the statement in Odo.

Lean-gz's decoder follows the same steps: `lake update LeanGz`, `LEAN_GZ_COMMIT` in that
script, and the `Spec.lean` files of Lean-gz's units.  So does Lean-sha256's hash:
`lake update LeanSha256`, `LEAN_SHA256_COMMIT`, and its `lean/LeanSha256/Hash/Spec.lean`.

The guest firmware's pin is a file, `firmware/lean-boot.json`; the
[guest firmware plan](planning/ODO_GUEST_FIRMWARE_PLAN.md) §6 says how to move it.

## 6. Versioning

```bash
python3 scripts/version_sync.py bump 0.1.1
python3 scripts/version_sync.py check
```

`bump` writes `docs/changelog/entries/v<x.y.z>.md` with its heading line;
replace `<summary>` and keep the entry to ten lines at most.  Never edit
`CHANGELOG.md`: it is the archive's index, which `bump` regenerates when it
folds a closed minor series (`scripts/changelog_entries.py`).

## 7. Running on the emulated Pi 5

[rpi5_machine](https://github.com/hatter6822/rpi5_machine) provides the
`raspi5b` QEMU machine the seLe4n kernel boots on; Odo runs on it once
seLe4n exposes virtualization (see `docs/REGISTERED_DEBT.md`).
