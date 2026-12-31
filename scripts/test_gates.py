#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Show that every gate fails on a change that breaks what it checks.

    scripts/test_gates.py [hygiene|lean|rust|emulator]      # one lane, or all

Each case takes a copy of the working tree, applies one change, runs one gate and
requires it to fail *with the diagnostic for that change*: a gate that fails
for another reason proves nothing.  Every gate is also run on an unchanged
copy, or on a permitted change, and must pass.  Changes keep the token a scanner might look for and break
the relation behind it.  The working tree is never modified.
"""

import concurrent.futures
import contextlib
import json
import os
import pathlib
import queue
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

VERSION = ["python3", "scripts/version_sync.py", "check"]
CHANGELOG = ["python3", "scripts/changelog_entries.py", "--check"]
DEPENDENCIES = ["python3", "scripts/check_dependency_policy.py"]
SAVED_METADATA = [*DEPENDENCIES, "--metadata", "saved-metadata.json"]
FIRMWARE = ["python3", "scripts/check_guest_firmware.py"]
FIRMWARE_PIN = "firmware/lean-boot.json"
NAMES = ["python3", "scripts/check_identifier_naming.py"]
BUILD = ["lake", "build"]
AUDIT = ["lake", "build", "OdoAudit"]
MODULES = ["lake", "lean", "tests/ModuleAudit.lean"]
COMPILED = ["lake", "build", "tests.CompiledCode"]
CARGO_BUILD = ["cargo", "build", "--workspace", "--locked"]
POOL = ["cargo", "test", "--locked", "-p", "odo-pool"]
SERVING = ["cargo", "build", "--locked", "-p", "odo-rt", "--example", "serving"]
MIRI = ["./scripts/check_undefined_behavior.sh"]
MONITOR = ["cargo", "test", "--locked", "-p", "odo-monitor"]
DISK = ["cargo", "test", "--locked", "-p", "odo-disk"]
NETWORK = ["cargo", "test", "--locked", "-p", "odo-network"]
TERMINAL = ["cargo", "test", "--locked", "-p", "odo-terminal"]
CONSOLE = ["cargo", "test", "--locked", "-p", "odo-console"]
ENTROPY = ["cargo", "test", "--locked", "-p", "odo-entropy"]
SWITCH = ["cargo", "test", "--locked", "-p", "odo-switch"]
SOCKETS = ["cargo", "test", "--locked", "-p", "odo-socket"]
SCREEN = ["cargo", "test", "--locked", "-p", "odo-screen"]
INPUT = ["cargo", "test", "--locked", "-p", "odo-input"]
COMPOSITOR = ["cargo", "test", "--locked", "-p", "odo-compositor"]
SEAT = ["cargo", "test", "--locked", "-p", "odo-seat"]
LOADER = ["cargo", "test", "--locked", "-p", "odo-kernel-loader"]
REPLAY = ["cargo", "test", "--locked", "-p", "odo-core-image"]
ALLOCATION = ["python3", "scripts/check_no_allocation.py"]
CENSUS = ["python3", "scripts/check_unsafe_census.py"]
EXAMPLES = ("(cd rust && cargo build --locked --release --target "
            "aarch64-unknown-none-softfloat -p odo-rt --examples)")
STOPS = ["bash", "-c", f"{EXAMPLES} && python3 scripts/check_component_stops.py"]
BENCH = ["bash", "-c", "(cd rust && cargo build --locked --release --target "
         "aarch64-unknown-none-softfloat -p odo-bench) && ./scripts/run_test_bench.sh"]
LINUX_ALONE, LINUX_BESIDE = (
    ["bash", "-c", "(cd rust && cargo build --locked --release --target "
     f"aarch64-unknown-none-softfloat -p odo-bench) && python3 scripts/run_linux_guest.py {runs}"]
    for runs in ("alone", "beside"))
HOSTILE = ["bash", "-c", "(cd rust && cargo build --locked --release --target "
           "aarch64-unknown-none-softfloat -p odo-bench) && python3 scripts/run_hostile_guest.py"]
SHARED_CONSOLE = ["bash", "-c", "(cd rust && cargo build --locked --release --target "
                  "aarch64-unknown-none-softfloat -p odo-bench) && python3 scripts/run_shared_console.py"]
SOCKET_CODE = "rust/odo-socket/src/lib.rs"
DISK_CODE = "rust/odo-disk/src/lib.rs"
DISTRIBUTION_PINS = "guests/distributions.json"
DISTRIBUTIONS = ["python3", "scripts/run_distribution.py", "pins"]
LINUX_FETCH = ["python3", "scripts/run_linux_guest.py", "fetch"]
LINUX_PIN = "guests/linux.json"
LINUX_PACKAGES = [f"rust/target/linux-guest/{name}.deb" 
                  for name in ("kernel", "modules", "modules-extra")]
FORMATTING = ["bash", "-c", f"{EXAMPLES} && python3 scripts/check_component_formatting.py"]
PRELUDE = "Odo/Prelude.lean"
TYPES = "rust/odo-types/src/lib.rs"
CORE = "Odo/Decode/Impl.lean"
START = "rust/odo-rt/src/start.rs"
MACHINE = "rust/odo-monitor/src/machine.rs"
OFFERS = "rust/odo-monitor/src/interrupts.rs"
BOARD = "rust/odo-monitor/src/board.rs"
LOAD = "rust/odo-kernel-loader/src/lib.rs"
CADA_HEAP = ".lake/packages/Cada/lean/Cada/Heap/Refinement.lean"
LEAN_GZ_PROOF = ".lake/packages/LeanGz/lean/LeanGz/Encoder/Theorems.lean"
LEAN_SHA256_PROOF = ".lake/packages/LeanSha256/lean/LeanSha256/Hash/Theorems.lean"


def edit(path, old, new):
    def apply(tree):
        text = (tree / path).read_text()
        if text.count(old) != 1:
            raise ValueError(f"{path}: {old!r} occurs {text.count(old)} times, expected 1")
        (tree / path).write_text(text.replace(old, new))

    return apply


def append(path, text):
    def apply(tree):
        with (tree / path).open("a") as f:
            f.write(text)

    return apply


def create(path, text):
    def apply(tree):
        (tree / path).parent.mkdir(parents=True, exist_ok=True)
        (tree / path).write_text(text)

    return apply


def both(*changes):
    def apply(tree):
        for change in changes:
            change(tree)

    return apply


def current_entry(tree, change):
    """Rewrite the changelog entry of the version lakefile.toml declares."""
    version = re.search(r'^version = "([^"]+)"$', (tree / "lakefile.toml").read_text(), re.MULTILINE)[1]
    path = tree / f"docs/changelog/entries/v{version}.md"
    path.write_text(change(path.read_text()))


def outside_crate(tree):
    outside = tree.parent / "outside"
    create("Cargo.toml", '[package]\nname = "outside"\nversion = "0.0.0"\n[workspace]\n')(outside)
    create("src/lib.rs", "")(outside)
    edit(
        "rust/odo-types/Cargo.toml",
        "[dependencies]\n",
        '[dependencies]\noutside = { path = "../../../outside" }\n',
    )(tree)
    relock(tree)


def optional_dependency(crate, url, rev):
    """One that Cargo leaves out of the resolved graph: its feature is off."""
    def change(tree):
        edit("rust/odo-types/Cargo.toml", "[dependencies]\n",
             f'[dependencies]\n{crate} = {{ git = "{url}", rev = "{rev}", '
             "optional = true }\n")(tree)
        metadata = ["cargo", "metadata", "--format-version", "1", "--no-deps"]
        saved = subprocess.run(
            metadata, cwd=tree / "rust", check=True, capture_output=True, text=True)
        (tree / "saved-metadata.json").write_text(saved.stdout)
    return change


def shell_opens_untrusted(tree):
    edit(
        "rust/odo-core-image/Cargo.toml",
        "[dependencies]\n",
        "[dependencies]\nodo-untrusted = { workspace = true }\n",
    )(tree)
    relock(tree)


def relock(tree):
    subprocess.run(
        ["cargo", "update", "--workspace", "--offline"],
        cwd=tree / "rust",
        check=True,
        capture_output=True,
    )


def lake_manifest(change):
    def apply(tree):
        path = tree / "lake-manifest.json"
        manifest = json.loads(path.read_text())
        change(manifest["packages"])
        path.write_text(json.dumps(manifest))

    return apply


def pin(packages, name):
    """The entry of the resolved Lake package `name`."""
    return next(p for p in packages if p["name"] == name)


def extra_package(packages):
    packages.append({**packages[0], "name": "batteries", "url": "https://example.invalid/b"})


CADA = "https://github.com/swva-technologies/cada"
CADA_COMMIT = "eb03d5f7f9c1d9a14e85d38bff3c8efe43c15419"
LEAN_BOOT = "https://github.com/swva-technologies/lean-boot"
LEAN_BOOT_COMMIT = "e58ff2a20d67aacb0c04e1dd3f79fe0298d5cbc4"
LEAN_BOOT_IMAGE = "61e4c562d2b86124bb3af892d06af01d1f7b489ca5412b09565615709997dd72"
# A commit of lean-boot's own before that one, which states another image.
LEAN_BOOT_EARLIER = "80a3c3a6a6f2ec4dcac49cb22233234836afa508"
LEAN_GZ = "https://github.com/swva-technologies/lean-gz"
LEAN_GZ_COMMIT = "f588c8be7898c40543ee1b168024a7de2c6e5bbb"
LEAN_SHA256 = "https://github.com/swva-technologies/lean-sha256"
LEAN_SHA256_COMMIT = "605911acb1f43183f86d6edebf260d7a529c5f29"


def lake_package(name, **changes):
    """Changes the entry of `name` in the resolved Lake packages."""
    return lake_manifest(lambda packages: pin(packages, name).update(changes))


def without_package(name):
    return lake_manifest(lambda packages: packages.remove(pin(packages, name)))


def editable(name):
    """Gives the tree a package of its own to change; the others stay shared."""

    def apply(tree):
        packages = tree / ".lake/packages"
        packages.unlink()
        packages.mkdir()
        for package in (ROOT / ".lake/packages").iterdir():
            if package.name == name:
                shutil.copytree(package, packages / name)
            else:
                (packages / package.name).symlink_to(package)

    return apply


def saved_crates(*crates):
    """Saves the tree's `cargo metadata` with (name, source) pairs added."""

    def apply(tree):
        meta = json.loads(subprocess.run(
            ["cargo", "metadata", "--format-version", "1", "--locked"],
            cwd=tree / "rust", check=True, capture_output=True, text=True,
        ).stdout)
        meta["packages"] += [
            {"name": name, "id": f"{source}#{name}", "source": source,
             "dependencies": []} for name, source in crates]
        (tree / "saved-metadata.json").write_text(json.dumps(meta))

    return apply


def kernel_crate(rev):
    """A seLe4n crate at `rev`, or at Lake's pin."""

    def apply(tree):
        commit = rev or pin(json.loads(
            (tree / "lake-manifest.json").read_text())["packages"], "seLe4n")["rev"]
        source = f"git+https://github.com/swva-technologies/seLe4n?rev={commit}#{commit}"
        saved_crates(("sele4n-types", source))(tree)

    return apply


def cada_crates(*names, rev=CADA_COMMIT, url=CADA):
    """Crates from the Cada repository."""
    return saved_crates(*[(name, f"git+{url}?rev={rev}#{rev}") for name in names])


def lean_gz_crates(*names, rev=LEAN_GZ_COMMIT, url=LEAN_GZ):
    """Crates from the Lean-gz repository."""
    return cada_crates(*names, rev=rev, url=url)


def shell(body):
    """Code in a crate that sees `Untrusted` and not `odo_untrusted::open`."""
    return append(TYPES, f"\n/// Planted.\npub fn planted(u: Untrusted<u64>) {body}\n")


def component(body):
    """Code in the runtime that uses a slot `s` for an endpoint."""
    return append("rust/odo-rt/src/slots.rs", f"""
/// Planted.
#[allow(clippy::missing_errors_doc)]
pub fn planted(
    s: Slot<sele4n_sys::cap::Endpoint>,
    t: &mut SlotTable<'_, sele4n_sys::cap::Endpoint>,
    n: &mut SlotTable<'_, sele4n_sys::cap::Notification>,
    call: fn(Cap<sele4n_sys::cap::Endpoint, sele4n_sys::cap::ReadOnly>),
) {{
    {body}
}}
""")


PLANTED = "/-- Planted. -/\n"
MODULE_DOC = "\n/-! Planted. -/\n"


def planted_module(name, imported):
    """A new Lean module importing `imported`, itself imported from the root."""
    return both(
        create(name.replace(".", "/") + ".lean", f"import {imported}\n" + MODULE_DOC),
        edit("Odo.lean", "import Odo.Prelude\n", f"import Odo.Prelude\nimport {name}\n"),
    )


# (lane, what is broken, gate, change, diagnostic expected in the output)
CASES = [
    ("hygiene", "one version site differs", VERSION,
     edit("docs/spec/ODO_SPEC.md", "**Version:** `", "**Version:** `9"), "ODO_SPEC.md: 9"),
    ("hygiene", "the current version's entry names another version", CHANGELOG,
     lambda tree: current_entry(tree, lambda text: text.replace("## v", "## v9", 1)),
     "the first line must be"),
    ("hygiene", "an entry past ten lines", CHANGELOG,
     lambda tree: current_entry(tree, lambda text: text + "line\n" * 10), "an entry has at most 10"),
    ("hygiene", "an entry of a closed series left unfolded", CHANGELOG,
     create("docs/changelog/entries/v0.0.1.md", "## v0.0.1 — Old\n"), "is closed"),
    ("hygiene", "an archive file the index does not list", CHANGELOG,
     create("docs/changelog/v0.0.md", "# Older\n"), "the index is stale"),
    ("hygiene", "a crate from outside the tree", DEPENDENCIES,
     outside_crate, "outside: path dependency outside the workspace"),
    ("hygiene", "a second Lake package", DEPENDENCIES,
     lake_manifest(extra_package), "'batteries': third-party"),
    ("hygiene", "Cargo and Lake pin different kernels", SAVED_METADATA,
     kernel_crate("0" * 40), "seLe4n pinned to 2 commits"),
    ("hygiene", "a shell crate that can open untrusted values", DEPENDENCIES,
     shell_opens_untrusted, "odo-core-image: depends on odo-untrusted"),
    # An empty diagnostic: a permitted change, which the gate must accept.
    ("hygiene", "a seLe4n crate at Lake's pin is accepted", SAVED_METADATA,
     kernel_crate(None), ""),
    ("hygiene", "Cada's three cores and its library are accepted at the pin", SAVED_METADATA,
     cada_crates("cada-pool", "cada-tree", "cada-heap"), ""),
    ("hygiene", "another crate of Cada's", SAVED_METADATA,
     cada_crates("cada-tree", "cada-image"), "cada-image: third-party dependency"),
    ("hygiene", "another crate of Cada's, declared and left out of the graph", SAVED_METADATA,
     optional_dependency("cada-image", CADA, CADA_COMMIT),
     "odo-types: declares a third-party dependency, cada-image"),
    ("hygiene", "Cada's core at another commit, declared and left out of the graph", SAVED_METADATA,
     optional_dependency("cada-tree", CADA, "0" * 40), "Cada is not at the one commit allowed"),
    ("hygiene", "Cada's cores at another commit", SAVED_METADATA,
     cada_crates("cada-tree", rev="0" * 40), "Cada is not at the one commit allowed"),
    ("hygiene", "Cargo and Lake pin different Cadas", SAVED_METADATA,
     cada_crates("cada-tree", rev="0" * 40), "Cada pinned to 2 commits"),
    ("hygiene", "a core of Cada's from another repository", SAVED_METADATA,
     cada_crates("cada-tree", url="https://github.com/swva-technologies/Topomalloc"),
     "cada-tree: third-party dependency"),
    ("hygiene", "a core of Cada's that brings a dependency", SAVED_METADATA,
     saved_crates(
         ("cada-tree", f"git+{CADA}?rev={CADA_COMMIT}#{CADA_COMMIT}"),
         ("libc", "registry+https://github.com/rust-lang/crates.io-index")),
     "libc: third-party dependency"),
    ("hygiene", "the Lean library Cada at another commit", DEPENDENCIES,
     lake_package("Cada", rev="0" * 40, inputRev="0" * 40), "Cada is not at the one commit allowed"),
    ("hygiene", "the Lean library Cada missing", DEPENDENCIES,
     without_package("Cada"), "lake-manifest.json resolves no Cada package"),
    ("hygiene", "the Lean library Cada from a branch", DEPENDENCIES,
     lake_package("Cada", inputRev="main"), "Cada: `rev` in lakefile.toml is not an exact commit"),
    ("hygiene", "the Lean library Cada from another repository", DEPENDENCIES,
     lake_package("Cada", url="https://example.invalid/cada"), "'Cada': third-party"),
    ("hygiene", "the Lean library Cada brought in by another package", DEPENDENCIES,
     lake_package("Cada", inherited=True), "'Cada': brought in by another package"),
    ("hygiene", "Lean-gz's decoder is accepted at the pin", SAVED_METADATA,
     lean_gz_crates("lean-gz"), ""),
    ("hygiene", "another crate of Lean-gz's", SAVED_METADATA,
     lean_gz_crates("lean-gz", "lean-gz-inflate"), "lean-gz-inflate: third-party dependency"),
    ("hygiene", "another crate of Lean-gz's, declared and left out of the graph", SAVED_METADATA,
     optional_dependency("lean-gz-crc32", LEAN_GZ, LEAN_GZ_COMMIT),
     "odo-types: declares a third-party dependency, lean-gz-crc32"),
    ("hygiene", "Lean-gz's decoder at another commit", SAVED_METADATA,
     lean_gz_crates("lean-gz", rev="0" * 40), "LeanGz is not at the one commit allowed"),
    ("hygiene", "Cargo and Lake pin different Lean-gzs", SAVED_METADATA,
     lean_gz_crates("lean-gz", rev="0" * 40), "LeanGz pinned to 2 commits"),
    ("hygiene", "Lean-gz's decoder from another repository", SAVED_METADATA,
     lean_gz_crates("lean-gz", url="https://example.invalid/lean-gz"),
     "lean-gz: third-party dependency"),
    ("hygiene", "the Lean library LeanGz at another commit", DEPENDENCIES,
     lake_package("LeanGz", rev="0" * 40, inputRev="0" * 40),
     "LeanGz is not at the one commit allowed"),
    ("hygiene", "the Lean library LeanGz missing", DEPENDENCIES,
     without_package("LeanGz"), "lake-manifest.json resolves no LeanGz package"),
    ("hygiene", "the Lean library LeanGz from a branch", DEPENDENCIES,
     lake_package("LeanGz", inputRev="main"),
     "LeanGz: `rev` in lakefile.toml is not an exact commit"),
    ("hygiene", "the Lean library LeanGz from another repository", DEPENDENCIES,
     lake_package("LeanGz", url="https://example.invalid/lean-gz"), "'LeanGz': third-party"),
    ("hygiene", "the Lean library LeanGz brought in by another package", DEPENDENCIES,
     lake_package("LeanGz", inherited=True), "'LeanGz': brought in by another package"),
    ("hygiene", "Lean-sha256's hash is accepted at the pin", SAVED_METADATA,
     cada_crates("lean-sha256", rev=LEAN_SHA256_COMMIT, url=LEAN_SHA256), ""),
    ("hygiene", "Lean-sha256's test program", SAVED_METADATA,
     cada_crates("lean-sha256-test", rev=LEAN_SHA256_COMMIT, url=LEAN_SHA256),
     "lean-sha256-test: third-party dependency"),
    ("hygiene", "Lean-sha256's hash at another commit", SAVED_METADATA,
     cada_crates("lean-sha256", rev="0" * 40, url=LEAN_SHA256),
     "LeanSha256 is not at the one commit allowed"),
    ("hygiene", "the Lean library LeanSha256 at another commit", DEPENDENCIES,
     lake_package("LeanSha256", rev="0" * 40, inputRev="0" * 40),
     "LeanSha256 is not at the one commit allowed"),
    ("hygiene", "firmware from an earlier commit under the pinned hash", FIRMWARE,
     edit(FIRMWARE_PIN, LEAN_BOOT_COMMIT, LEAN_BOOT_EARLIER),
     f"guest firmware: {LEAN_BOOT_EARLIER} states another image"),
    ("hygiene", "firmware with a hash its commit does not state", FIRMWARE,
     edit(FIRMWARE_PIN, LEAN_BOOT_IMAGE, "0" * 64),
     f"guest firmware: {LEAN_BOOT_COMMIT} states another image"),
    ("hygiene", "firmware from a branch", FIRMWARE,
     edit(FIRMWARE_PIN, LEAN_BOOT_COMMIT, "main"), "guest firmware: lean-boot.json: wrong commit"),
    ("hygiene", "firmware from another repository", FIRMWARE,
     edit(FIRMWARE_PIN, LEAN_BOOT, "https://example.invalid/lean-boot"),
     "guest firmware: lean-boot.json: wrong repository"),
    ("hygiene", "a distribution's image from elsewhere", DISTRIBUTIONS,
     edit(DISTRIBUTION_PINS, "https://cloud-images.ubuntu.com", "https://cloud-images.example.invalid"),
     "distribution: distributions.json: wrong ubuntu.image"),
    ("hygiene", "a distribution's image that no hash pins", DISTRIBUTIONS,
     edit(DISTRIBUTION_PINS, '"sha256": "7796', '"sha1": "7796'),
     "distribution: distributions.json: wrong ubuntu.sha1, ubuntu.sha256"),
    ("hygiene", "the firmware's code linked into Odo", SAVED_METADATA,
     saved_crates(("lean-boot-queue", f"git+{LEAN_BOOT}?rev={LEAN_BOOT_COMMIT}#{LEAN_BOOT_COMMIT}")),
     "lean-boot-queue: third-party dependency"),
    ("hygiene", "the firmware's Lean library in Odo's proofs", DEPENDENCIES,
     lake_manifest(lambda packages: packages.append(
         {**packages[0], "name": "LeanBoot", "url": LEAN_BOOT})),
     "'LeanBoot': third-party"),
    ("hygiene", "a plan code in a file name", [*NAMES, "paths"],
     create("scripts/vm3_helper.sh", ""), "scripts/vm3_helper.sh"),
    ("hygiene", "a memory plan code in a file name", [*NAMES, "paths"],
     create("scripts/mm4_helper.sh", ""), "scripts/mm4_helper.sh"),

    ("lean", "a declared axiom", AUDIT,
     append(PRELUDE, f"\n{PLANTED}axiom planted : 1 = 2\n"), "planted is an axiom declaration"),
    ("lean", "a sorry with its warning silenced", AUDIT,
     append(PRELUDE, "\nset_option warningAsError false in\n"
            f"{PLANTED}theorem planted : 1 = 2 := sorry\n"), "planted depends on sorryAx"),
    ("lean", "a native_decide proof", AUDIT,
     append(PRELUDE, f"\n{PLANTED}theorem planted : 2 ^ 10 = 1024 := by native_decide\n"),
     "planted depends on "),
    ("lean", "a cited theorem weakened", AUDIT,
     edit(PRELUDE, "(h : a.code = b.code) : a = b",
          "(h : a.code = b.code) (_ : a ≠ .notFound) : a = b"), "tests/TheoremSurface.lean"),
    ("lean", "a cited theorem of Cada's weakened", AUDIT,
     both(editable("Cada"),
          edit(CADA_HEAP, "(hs : h.Stands s) (cs : List Call) :",
               "(hs : h.Stands s) (cs : List Call)\n    (_ : cs.length < 2) :"),
          edit(CADA_HEAP, "| cons c cs ih => exact ih (call_eq hs c).1",
               "| cons c cs ih =>\n    exact ih (call_eq hs c).1 (by simp only [List.length_cons] at *; omega)")),
     "tests/TheoremSurface.lean"),
    ("lean", "a grant that does not count the blocks it divides", AUDIT,
     edit("Odo/Grant/Spec.lean", "if r.ids < total Need.ids needs + 2 * splits then",
          "if r.ids < total Need.ids needs then"),
     "Odo/Grant/Theorems.lean"),
    ("lean", "a cited theorem of Lean-gz's weakened", AUDIT,
     both(editable("LeanGz"),
          edit(LEAN_GZ_PROOF, "    (h : bytes.length ≤ capacity) :\n    gunzip capacity",
               "    (h : bytes.length ≤ capacity) (_ : rest = []) :\n    gunzip capacity")),
     "tests/TheoremSurface.lean"),
    ("lean", "a cited theorem of Lean-sha256's weakened", AUDIT,
     both(editable("LeanSha256"),
          edit(LEAN_SHA256_PROOF, "theorem constants_eq_cubeRoots :",
               "theorem constants_eq_cubeRoots (_ : constants.length = 64) :")),
     "tests/TheoremSurface.lean"),
    ("lean", "a specification importing the kernel", MODULES,
     planted_module("Odo.Planted.Spec", "SeLe4n.Prelude"),
     "Odo.Planted.Spec: reaches seLe4n outside Odo.System"),
    ("lean", "a proof reaching the kernel through another module", MODULES,
     planted_module("Odo.Planted.Theorems", "Odo.System"),
     "Odo.Planted.Theorems: reaches seLe4n outside Odo.System"),
    ("lean", "a specification importing a refinement", MODULES,
     planted_module("Odo.Planted.Spec", "Odo.Lanes.Refinement"),
     "Odo.Planted.Spec: imports Odo.Lanes.Refinement, which a Spec may not import"),
    ("lean", "a specification importing code", MODULES,
     planted_module("Odo.Planted.Spec", "Odo.Timer.Impl"),
     "Odo.Planted.Spec: imports Odo.Timer.Impl, which a Spec may not import"),
    ("lean", "code importing theorems", MODULES,
     planted_module("Odo.Planted.Impl", "Odo.Timer.Theorems"),
     "Odo.Planted.Impl: imports Odo.Timer.Theorems, which an Impl may not import"),
    ("lean", "a refinement importing theorems", MODULES,
     planted_module("Odo.Planted.Refinement", "Odo.Timer.Theorems"),
     "Odo.Planted.Refinement: imports Odo.Timer.Theorems, which a Refinement may not import"),
    ("lean", "code that may import code and refinements", MODULES,
     both(create("Odo/Planted/Impl.lean", "import Odo.Timer.Refinement\nimport Odo.Timer.Impl\n" + MODULE_DOC),
          edit("Odo.lean", "import Odo.Prelude\n", "import Odo.Prelude\nimport Odo.Planted.Impl\n")), ""),
    ("lean", "a module importing a library Odo may not use", MODULES,
     planted_module("Odo.Planted.Spec", "Lean.Data.Json"),
     "Odo.Planted.Spec: imports Lean.Data.Json, of a library Odo may not use"),
    ("lean", "a module importing Cada's other library", MODULES,
     both(editable("Cada"), planted_module("Odo.Planted.Spec", "CadaTable")),
     "Odo.Planted.Spec: imports CadaTable, of a library Odo may not use"),
    ("lean", "a module importing Lean-gz's other library", MODULES,
     both(editable("LeanGz"),
          planted_module("Odo.Planted.Refinement", "LeanGzAudit.Consistent")),
     "Odo.Planted.Refinement: imports LeanGzAudit.Consistent, of a library Odo may not use"),
    ("lean", "a specification importing Lean-gz's code", MODULES,
     planted_module("Odo.Planted.Spec", "LeanGz.Gzip.Impl"),
     "Odo.Planted.Spec: imports LeanGz.Gzip.Impl, which is not a specification"),
    ("lean", "a specification importing Lean-sha256's code", MODULES,
     planted_module("Odo.Planted.Spec", "LeanSha256.Hash.Impl"),
     "Odo.Planted.Spec: imports LeanSha256.Hash.Impl, which is not a specification"),
    ("lean", "a module importing Lean-sha256's other library", MODULES,
     both(editable("LeanSha256"),
          planted_module("Odo.Planted.Refinement", "LeanSha256Audit.Layout")),
     "Odo.Planted.Refinement: imports LeanSha256Audit.Layout, of a library Odo may not use"),
    ("lean", "a specification importing Cada's theorems", MODULES,
     planted_module("Odo.Planted.Spec", "Cada.BlockTree.Theorems"),
     "Odo.Planted.Spec: imports Cada.BlockTree.Theorems, which is not a specification"),
    ("lean", "a specification importing a part of Cada's code", MODULES,
     planted_module("Odo.Planted.Spec", "Cada.Pool.Impl.State"),
     "Odo.Planted.Spec: imports Cada.Pool.Impl.State, which is not a specification"),
    ("lean", "a specification importing all of Cada", MODULES,
     planted_module("Odo.Planted.Spec", "Cada"),
     "Odo.Planted.Spec: imports Cada, which is not a specification"),
    ("lean", "a specification importing a unit's within a unit of Cada", MODULES,
     planted_module("Odo.Planted.Spec", "Cada.BlockTree.Number.Spec"), ""),
    ("lean", "a module in no unit", MODULES,
     planted_module("Odo.Planted", "Odo.Prelude"), "Odo.Planted: outside the layout"),
    ("lean", "a unit's file of a fifth kind", MODULES,
     planted_module("Odo.Planted.Lemmas", "Odo.Prelude"), "Odo.Planted.Lemmas: outside the layout"),
    ("lean", "a new module in the layout by role", MODULES,
     planted_module("Odo.Spec.Planted", "Odo.Prelude"), "Odo.Spec.Planted: outside the layout"),
    ("lean", "a file split into parts that still declares something", MODULES,
     both(create("Odo/Planted/Spec/First.lean", MODULE_DOC),
          both(create("Odo/Planted/Spec.lean", "import Odo.Planted.Spec.First\n" + MODULE_DOC +
                      f"\n{PLANTED}def planted : Nat := 0\n"),
               edit("Odo.lean", "import Odo.Prelude\n", "import Odo.Prelude\nimport Odo.Planted.Spec\n"))),
     "Odo.Planted.Spec: declares something, and may only import"),
    ("lean", "a module nothing imports", MODULES,
     create("Odo/Planted/Spec.lean", MODULE_DOC), "Spec.lean: not imported"),
    ("lean", "a compiled definition among theorems", COMPILED,
     append("Odo/Timer/Theorems.lean", f"\n{PLANTED}def planted (x : UInt64) : UInt64 := x + 1\n"),
     "planted: compiled in Odo.Timer.Theorems, which holds proofs"),
    ("lean", "a private compiled definition in a refinement", COMPILED,
     append("Odo/Timer/Refinement.lean",
            f"\n{PLANTED}private def planted (x : UInt64) : UInt64 := x + 1\n"),
     "compiled in Odo.Timer.Refinement, which holds proofs"),
    ("lean", "code that ships and calls a specification", COMPILED,
     both(edit("Odo/Timer/Impl.lean", "\n/-!\n# The generic timer: the core",
               "\nimport Odo.Timer.Spec\n\n/-!\n# The generic timer: the core"),
          append("Odo/Timer/Impl.lean",
                 f"\n{PLANTED}@[export odo_core_planted]\ndef planted (x : UInt64) : UInt64 :=\n"
                 "  Odo.Spec.Timer.Timer.readControl ⟨true, x == 0, x⟩ x\n")),
     "ships from Odo.Timer.Spec, which is not an Impl file"),
    ("lean", "a specification that is exported", COMPILED,
     edit("Odo/Timer/Spec.lean", "def count (system offset : UInt64)",
          "@[export planted] def count (system offset : UInt64)"),
     "ships from Odo.Timer.Spec, which is not an Impl file"),
    ("lean", "another function in the place of a proved one", COMPILED,
     edit("Odo/Timer/Impl.lean", "\nend Odo.Core.Timer",
          f"\n{PLANTED}def plantedOther (x : UInt64) : UInt64 := x + 1\n"
          f"\n{PLANTED}@[implemented_by plantedOther] def planted (x : UInt64) : UInt64 := x\n"
          "\nend Odo.Core.Timer"),
     "plantedOther runs in its place"),
    ("lean", "C in the place of a proved function", COMPILED,
     edit("Odo/Timer/Impl.lean", "\nend Odo.Core.Timer",
          f"\n{PLANTED}@[extern c inline \"(#1 + 1)\"] def planted (x : UInt64) : UInt64 := x\n"
          "\nend Odo.Core.Timer"),
     "C runs in its place"),
    ("lean", "a plan code in a Lean name", [*NAMES, "lean"],
     append(PRELUDE, f"\n{PLANTED}def vm3Planted : Nat := 0\n"), "vm3Planted"),

    ("rust", "a plan code in a private field", [*NAMES, "rust"],
     edit("rust/odo-types/src/ids.rs", "pub struct VmId(u32);",
          "pub struct VmId(u32);\nstruct Planted { vm3_field: u32 }"), "vm3_field"),
    ("rust", "a plan code in a target-only item", [*NAMES, "rust"],
     append(TYPES, '\n#[cfg(target_os = "none")]\nfn vm3_planted() {}\n'),
     "vm3_planted"),
    ("rust", "unsafe code", CARGO_BUILD,
     both(edit(TYPES, "#![forbid(unsafe_code)]\n", ""),
          append(TYPES, "\nunsafe fn planted() {}\n")),
     "declaration of an `unsafe` function"),
    ("rust", "an untrusted value compared", CARGO_BUILD,
     shell("-> bool { u == Untrusted::new(0) }"), "error[E0369]: binary operation `==`"),
    ("rust", "an untrusted value used as an index", CARGO_BUILD,
     shell("-> u8 { [0_u8; 4][u] }"), "cannot be indexed by `Untrusted<u64>`"),
    ("rust", "an untrusted value converted", CARGO_BUILD,
     shell("-> u64 { u64::from(u) }"), "`u64: From<Untrusted<u64>>` is not satisfied"),
    ("rust", "an untrusted value formatted", CARGO_BUILD,
     shell('{ let _ = format_args!("{u:?}"); }'), "`Untrusted<u64>` doesn't implement `Debug`"),
    ("rust", "an untrusted value's content read", CARGO_BUILD,
     shell("-> u64 { u.0 }"), "error[E0616]: field `0`"),
    ("rust", "a library function that allocates", ALLOCATION,
     append(TYPES, "\nextern crate alloc;\n/// Planted.\n#[inline]\npub fn planted() -> usize {\n"
            "    let mut v = alloc::vec::Vec::new();\n    v.push(1_u8);\n    v.len()\n}\n"),
     "libodo_types.rlib: alloc::vec::Vec"),
    ("rust", "a core that allocates", CARGO_BUILD,
     edit(CORE, "  else 0\n", "  else UInt64.ofNat (esr.toNat + 1)\n"),
     "undefined symbol: lean_big_uint64_to_nat"),
    ("rust", "a core that reads a constant nothing sets", CARGO_BUILD,
     both(edit(CORE, "/-- Decodes a syndrome",
               "@[noinline] private def twice (w : UInt64) : UInt64 := w + w\n\n"
               "private def planted : UInt64 := twice 1\n\n/-- Decodes a syndrome"),
          edit(CORE, "  else 0\n", "  else planted\n")),
     "a constant that only Lean's module initialiser would set"),
    ("rust", "a core whose type is not the declared one", CARGO_BUILD,
     edit(CORE, "def decode (esr : UInt64) :", "def decode (esr : UInt64) (_ : UInt64) :"),
     "odo_core_decode is not uint64_t(uint64_t)"),
    ("rust", "a restarted component that takes a ticket from before", POOL,
     edit("rust/odo-pool/src/lib.rs",
          "start_named(memory, capacity, longest, Generations::ALL, name)",
          "start_named(memory, capacity, longest, Generations::ALL, name & 0xffff)"),
     "a_component_that_restarts_refuses_every_ticket_from_before ... FAILED"),
    ("rust", "a pool that promises longer runs than it can have", POOL,
     edit("rust/odo-pool/src/lib.rs", "if longest > LONGEST_RUN {", "if longest > capacity {"),
     "a_pool_that_cannot_be_is_refused ... FAILED"),
    ("rust", "a slot given to a table of another kind", CARGO_BUILD,
     component("let _ = (n.give_back(s), t, call);"),
     "expected `Slot<Notification>`, found `Slot<Endpoint>`"),
    ("rust", "a slot given back twice", CARGO_BUILD,
     component("let _ = (t.give_back(s), t.give_back(s), n, call);"),
     "use of moved value: `s`"),
    ("rust", "a capability of another kind used", CARGO_BUILD,
     component("let _ = (n.take().map(|h| call(h.filled().cap())), s, t);"),
     "expected `Cap<Endpoint, ReadOnly>`, found `Cap<Notification,"),
    ("rust", "a capability used with rights it lacks", CARGO_BUILD,
     component("call(s.filled::<sele4n_sys::cap::GrantRights>().cap()); let _ = (t, n);"),
     "expected `Cap<Endpoint, ReadOnly>`, found `Cap<Endpoint, GrantRights>`"),
    ("emulator", "a component that formats text", FORMATTING,
     edit("rust/odo-rt/examples/empty.rs", "fn component(_argument: u64) {}",
          "struct Sink(u64);\n"
          "impl core::fmt::Write for Sink {\n"
          "    fn write_str(&mut self, s: &str) -> core::fmt::Result {\n"
          "        self.0 = core::hint::black_box(self.0 + s.len() as u64);\n"
          "        Ok(())\n    }\n}\n"
          "fn component(argument: u64) {\n"
          "    let _ = core::fmt::write(&mut Sink(0), format_args!(\"{argument:?}\"));\n}"),
     "FAIL empty: core::fmt"),
    ("rust", "a message core that lets a byte carry more", REPLAY,
     edit("Odo/Message/Impl.lean", "detail == 257 && value >>> 8 == 0", "detail == 257 && value >>> 9 == 0"),
     "message: Err(DiffersAt("),
    ("rust", "a validator that lets a channel run backwards", REPLAY,
     edit("Odo/Manifest/Impl.lean", "then flowsTo sourceLabel targetLabel else",
          "then flowsTo targetLabel sourceLabel else"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator that adds every budget to core 0", REPLAY,
     edit("Odo/Manifest/Impl.lean", "(used + share <<< shift)", "(used + share)"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator loop that forgets what the programs were given", REPLAY,
     edit("rust/odo-core-manifest/src/lib.rs", "self.each(Table::Vcpus, used,",
          "self.each(Table::Vcpus, used & 0,"),
     "left: Err(DiffersAt("),
    ("rust", "a validator that lets two windows look alike", REPLAY,
     edit("Odo/Manifest/Impl.lean", "color == otherColor) ||", "color != otherColor) ||"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator loop that compares no window with the last", REPLAY,
     edit("rust/odo-core-manifest/src/lib.rs", "in a.saturating_add(1)..windows {",
          "in a.saturating_add(1)..windows.saturating_sub(1) {"),
     "left: Err(DiffersAt("),
    ("rust", "a validator that lets two machines have one address", REPLAY,
     edit("Odo/Manifest/Impl.lean", "need (address == 0 || address != other) 35",
          "need (address == 0 || address <= other) 35"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator that lets others share RAM that is no device's", REPLAY,
     edit("Odo/Manifest/Impl.lean", "(offset == 0x800000 && address != 0 &&", "(offset == 0x800000 &&"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator that lets a window's pool be too small", REPLAY,
     edit("Odo/Manifest/Impl.lean", "decide (pictures ≤ length)", "decide (pictures ≤ length + 0x200000)"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator loop that puts no RAM after the first region", REPLAY,
     edit("rust/odo-core-manifest/src/plan.rs", "            offset = end;\n",
          "            offset = offset.max(end.min(length));\n"),
     "left: Err(DiffersAt("),
    ("rust", "a machine said to start from the image beside its own", REPLAY,
     edit("rust/odo-core-manifest/src/plan.rs", "self.image(field.checked_sub(1)?)", "self.image(field)"),
     "left: Err(DiffersAt("),
    ("rust", "a machine whose frames flow where its domain's do not", REPLAY,
     edit("rust/odo-core-manifest/src/plan.rs", ".checked_shr(low(domain(*other)))", ".checked_shr(low(domain(*other) / 2))"),
     "left: Err(DiffersAt("),
    ("rust", "a command line that is not the manifest's", MONITOR,
     edit("rust/odo-monitor/src/start.rs", "if !File::is_right(images.command_line.as_ref()) {",
          "if !File::is_right(images.initramfs.as_ref()) {"),
     "a_file_without_its_hash_is_not_started ... FAILED"),
    ("emulator", "a guest that goes on after an access that is to end it", BENCH,
     edit(BOARD, "unclaimed: if plan.ends {", "unclaimed: if plan.ends && plan.disk {"),
     "bench: expected Some(Unclaimed)"),
    ("rust", "unsafe code that allows itself", CENSUS,
     both(edit(TYPES, "#![forbid(unsafe_code)]\n", ""),
          append(TYPES, "\n/// Planted.\n#[allow(unsafe_code)]\npub fn planted() {\n"
                 "    // SAFETY: none.\n    unsafe {}\n}\n")),
     "odo-types/src/lib.rs:28: unsafe code"),
    ("rust", "shared memory reached around its module", CENSUS,
     append(START, "\n/// Planted.\n///\n/// # Safety\n///\n/// None.\n"
            "#[allow(clippy::disallowed_methods)]\npub unsafe fn planted(p: *const u32) -> u32 {\n"
            "    // SAFETY: none.\n    unsafe { p.read_volatile() }\n}\n"),
     "odo-rt/src/start.rs:82: a volatile access"),
    ("emulator", "a return reported as a panic", STOPS,
     edit(START, "returned = const RETURNED", "returned = const PANICKED"),
     "FAIL empty: SIGTRAP, brk #0xd01"),
    ("emulator", "a stack above the component's data", STOPS,
     both(edit("rust/odo-rt/component.ld", "  .stack (NOLOAD) : { KEEP(*(.bss.component_stack)) __stack_top = .; } :stack\n", ""),
          edit("rust/odo-rt/component.ld", "  .bss (NOLOAD)", "  .stack (NOLOAD) : ALIGN(0x1000) "
               "{ KEEP(*(.bss.component_stack)) __stack_top = .; } :stack\n  .bss (NOLOAD)")),
     "FAIL overflowing"),
    ("rust", "a core that answers wrongly", REPLAY,
     edit(CORE, "else 0x1ffc1c0", "else 0x1ff81c0"), "Differs("),
    ("rust", "a core that accepts overlapping segments", REPLAY,
     edit("Odo/Elf/Impl.lean", "decide (lowest ≤ address)", "decide (lowest ≤ address + 0x1000)"),
     "elf: Err(DiffersAt("),
    ("rust", "a core whose bound wraps", REPLAY,
     edit("Odo/Bundle/Impl.lean", "decide (length ≤ total) &&\n      decide (offset ≤ total - length)",
          "decide (offset + length ≤ total)"),
     "bundle: Err(DiffersAt("),
    ("rust", "a core that gives the kernel's exits to the monitor", REPLAY,
     edit(CORE, "if k < 3 then", "if k < 2 then"), "exits_agree_with_the_specification"),
    ("rust", "a search that misses a region's first byte", REPLAY,
     edit("Odo/MemoryMap/Impl.lean", "if base ≤ address then", "if base < address then"),
     "memory_maps_agree_with_the_specification"),
    ("rust", "an exception that leaves the guest's interrupts unmasked", REPLAY,
     edit("Odo/Exception/Impl.lean", "0x1000) ||| 0x3c5", "0x1000) ||| 0x345"),
     "exception: Err(DiffersAt("),
    ("rust", "a guest shown a performance monitor", REPLAY,
     edit("Odo/SystemRegister/Impl.lean", "0x101006", "0x101106"),
     "system register: Err(DiffersAt("),
    ("rust", "a processor that is on before it has run", REPLAY,
     edit("Odo/Power/Impl.lean", "set states count target 3", "set states count target 1"),
     "power: Err(DiffersAt("),
    ("rust", "an initial file system too far from its kernel", REPLAY,
     edit("Odo/KernelImage/Impl.lean", "0x40000000) ≤ 0x800000000", "0x40000000) ≤ 0x900000000"),
     "kernel image: Err(DiffersAt("),
    ("rust", "a loader that lets a program's segments overlap", REPLAY,
     edit("rust/odo-core-elf/src/lib.rs", "self.lowest = next;", "self.lowest = next.min(0x1000);"),
     "whole program files: Err(DiffersAt("),
    ("rust", "a bundle whose first item may cover the table", REPLAY,
     edit("rust/odo-core-bundle/src/lib.rs", "saturating_add(32)", "saturating_mul(0)"),
     "whole bundles: Err(DiffersAt("),
    ("rust", "a processor started with the wrong context", REPLAY,
     edit("rust/odo-core-power/src/lib.rs", "linked::odo_core_power_argument(x0, x3)",
          "linked::odo_core_power_argument(x0, x2)"),
     "whole power calls: Err(DiffersAt("),
    ("rust", "a kernel header read at the wrong word", REPLAY,
     edit("rust/odo-core-kernel-image/src/lib.rs", "[1, 2, 7].map(", "[1, 2, 6].map("),
     "whole kernel placements: Err(DiffersAt("),
    ("rust", "a kernel whose hash is compared only in part", REPLAY,
     edit(LOAD, "digest(file).as_ref() != Some(hash)",
          "digest(file).is_none_or(|ours| ours[..3] != hash[..3])"),
     "whole kernel loads: Err(DiffersAt("),
    ("rust", "a gzip member taken for a plain kernel", REPLAY,
     edit(LOAD, "file.starts_with(&[0x1f, 0x8b])", "file.starts_with(&[0x1f, 0x8b, 9])"),
     "whole kernel loads: Err(DiffersAt("),
    ("rust", "too little room for a kernel's first bytes", REPLAY,
     edit(LOAD, "const PEEK_ROOM: usize = 65_600;", "const PEEK_ROOM: usize = 65;"),
     "whole kernel loads: Err(DiffersAt("),
    ("rust", "a short kernel placed by an earlier one's header", REPLAY,
     edit(LOAD, "if written == limit", "if written <= limit"),
     "whole kernel loads: Err(DiffersAt("),
    ("rust", "bytes after a gzip member let through", REPLAY,
     edit(LOAD, "if consumed == length_of(file)", "if consumed <= length_of(file)"),
     "whole kernel loads: Err(DiffersAt("),
    ("rust", "a kernel not placed again by its real length", REPLAY,
     edit(LOAD, "header, length, beside)?;", "header, length_of(header), beside)?;"),
     "whole kernel loads: Err(DiffersAt("),
    ("rust", "a header read past the kernel's end", LOADER,
     edit(LOAD, ".get(..length)?", ".get(..length.max(HEADER_LENGTH))?"),
     "a_header_that_the_kernel_does_not_fill_is_refused ... FAILED"),
    ("rust", "a kernel accepted away from its address", LOADER,
     edit(LOAD, "layout.kernel)? != start", "layout.kernel)? > start"),
     "a_kernel_away_from_the_address_its_header_asks_for_is_refused ... FAILED"),
    ("rust", "a device tree whose processors all have the same number", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "else if k == 119 then i\n", "else if k == 119 then 0\n"),
     "device tree: Err(DiffersAt("),
    ("rust", "a command line cut to whole words", REPLAY,
     edit("rust/odo-core-device-tree/src/lib.rs", "command_line.chunks(4)",
          "command_line.chunks_exact(4)"),
     "whole device trees: Err(DiffersAt("),
    ("rust", "a guest that disables what processors send each other", REPLAY,
     edit("Odo/Distributor/Impl.lean", "if block == 0 then 0xffff else 0",
          "if block == 0 then 0xfffe else 0"),
     "distributor: Err(DiffersAt("),
    ("rust", "an interrupt sent to one processor too few", REPLAY,
     edit("rust/odo-core-distributor/src/lib.rs", "for recipient in 0..self.processors {",
          "for recipient in 1..self.processors {"),
     "whole distributor runs: Err(DiffersAt("),
    ("rust", "an interrupt taken for the more urgent when it is the less", REPLAY,
     edit("Odo/Distributor/Impl.lean", "&& key < best then key", "&& key > best then key"),
     "distributor: Err(DiffersAt("),
    ("rust", "an interrupt offered to a processor that holds it", REPLAY,
     edit("rust/odo-core-distributor/src/lib.rs", "/ TO_A_BANK) == block {",
          "/ TO_A_BANK) > block {"),
     "whole distributor runs: Err(DiffersAt("),
    ("rust", "a masked timer that still interrupts", REPLAY,
     edit("Odo/Timer/Impl.lean", "if control == 1 && compare ≤ count then 1",
          "if control != 0 && compare ≤ count then 1"),
     "timer: Err(DiffersAt("),
    ("rust", "vectors kept after the specification changed", REPLAY,
     edit("Odo/Timer/Spec.lean", "then 4 else 0)", "then 8 else 0)"),
     "timer: Err(DiffersAt("),
    ("rust", "a picture drawn a pixel into its frame", REPLAY,
     edit("Odo/Windows/Impl.lean", "bottom ≤ y || right ≤ x then", "bottom ≤ y || right < x then"),
     "windows: Err(DiffersAt("),
    ("rust", "a screen drawn from the window behind", REPLAY,
     edit("rust/odo-core-windows/src/lib.rs", "let mut windows = self.shown().iter();",
          "let mut windows = self.shown().iter().rev();"),
     "whole desks: Err(DiffersAt("),
    ("rust", "a part copied though it ends below its picture", REPLAY,
     edit("Odo/Display/Impl.lean", "&& high corner + high extent ≤ high size then 1",
          "&& high corner ≤ high size then 1"),
     "display: Err(DiffersAt("),
    ("rust", "a picture copied from the wrong place in its second piece", REPLAY,
     edit("rust/odo-core-display/src/lib.rs", "from: at.wrapping_sub(start),", "from: at,"),
     "whole displays: Err(DiffersAt("),
    ("rust", "a picture still on the screen after its guest forgot it", REPLAY,
     edit("rust/odo-core-display/src/lib.rs",
          "self.shown = self.shown.filter(|shown| shown.slot != slot);", "let _ = slot;"),
     "whole displays: Err(DiffersAt("),
    ("rust", "a chord without its Alt key", REPLAY,
     edit("Odo/Focus/Impl.lean", "second &&& 0x1000000000 != 0) then 2",
          "second &&& 0x1000000000 == 0) then 2"),
     "focus: Err(DiffersAt("),
    ("rust", "a machine that gains the focus with the last one's keys held", REPLAY,
     edit("rust/odo-core-focus/src/lib.rs", "core::mem::take(&mut self.told)", "self.told.clone()"),
     "whole seats: Err(DiffersAt("),
    ("rust", "a key held for good, as its machine lost the focus before it went up", REPLAY,
     edit("rust/odo-core-focus/src/lib.rs", "if answer != 0 || !down {", "if answer != 0 {"),
     "whole seats: Err(DiffersAt("),
    ("rust", "an order to the terminal that a machine's text gives", REPLAY,
     edit("Odo/Multiplexer/Impl.lean", "else if byte == 27 then 1\n", "else if byte == 27 then 0x1b0100\n"),
     "multiplexer: Err(DiffersAt("),
    ("rust", "a machine that hears the key that leads back to Odo", REPLAY,
     edit("Odo/Multiplexer/Impl.lean", "else if byte == 29 then 0\n", "else if byte == 29 then focus <<< 8\n"),
     "multiplexer: Err(DiffersAt("),
    ("rust", "what Odo says in the middle of a machine's row", REPLAY,
     edit("rust/odo-core-multiplexer/src/lib.rs", "        if place == 2 {\n            self.close(send);\n        }\n", ""),
     "whole terminals: Err(DiffersAt("),
    ("rust", "a long row that goes on without a word of it", REPLAY,
     edit("rust/odo-core-multiplexer/src/lib.rs", "stream.goes_on = full;", "let _ = full;"),
     "whole terminals: Err(DiffersAt("),
    ("rust", "a timer set without the guest's offset", REPLAY,
     edit("rust/odo-core-timer/src/lib.rs", "timer_remaining(self.count(system), value)",
          "timer_remaining(system, value)"),
     "whole timer runs: Err(DiffersAt("),
    ("rust", "a driver that skips a step in bringing a device up", REPLAY,
     edit("Odo/VirtioTransport/Impl.lean", "bits == 2 * phase + 1 then status + phase + 1",
          "phase < bits then status + phase + 1"),
     "virtio transport: Err(DiffersAt("),
    ("rust", "a queue enabled though its used ring runs past the end of RAM", REPLAY,
     edit("rust/odo-core-virtio-transport/src/lib.rs", "(1, available), (2, used)]",
          "(1, available), (1, used)]"),
     "whole virtio transport runs: Err(DiffersAt("),
    ("rust", "a reset that shows as finished while the device still holds its queues", REPLAY,
     edit("Odo/VirtioTransport/Impl.lean", "if phase == 15 then 0x30020", "if phase == 15 then 0x30000"),
     "virtio transport: Err(DiffersAt("),
    ("rust", "a confined device's queue checked against all of the guest's RAM", REPLAY,
     edit("rust/odo-core-virtio-transport/src/lib.rs", "Some(pool) => usable(pool, queue, limit)",
          "Some(_) => usable(guest, queue, limit)"),
     "whole virtio transport runs: Err(DiffersAt("),
    ("rust", "a chain that names one descriptor twice", REPLAY,
     edit("Odo/Virtqueue/Impl.lean", "&&& 1 != 0 then 2 else 0", "&&& 1 != 0 then 0 else 0"),
     "virtqueue: Err(DiffersAt("),
    ("rust", "a descriptor read again after it was checked", REPLAY,
     edit("rust/odo-core-virtqueue/src/lib.rs",
          "let length = Untrusted::new(detail & 0xffff_ffff);",
          "let [_, again] = rings.descriptor(position(entry)).map(open);\n"
          "            let length = Untrusted::new(again & 0xffff_ffff);"),
     "whole virtqueue runs: Err(DiffersAt("),
    ("rust", "an interrupt sent before the chain the driver waits for", REPLAY,
     edit("Odo/Virtqueue/Impl.lean", "&&& 0xffff < owed then", "&&& 0xffff ≤ owed then"),
     "virtqueue: Err(DiffersAt("),
    ("rust", "a device that sleeps waiting for the wrong chain", REPLAY,
     edit("rust/odo-core-virtqueue/src/lib.rs", "rings.listen(low(self.taken));",
          "rings.listen(low(self.given));"),
     "whole virtqueue runs: Err(DiffersAt("),
    ("rust", "a disk request that runs past the last sector", REPLAY,
     edit("Odo/VirtioDevice/Impl.lean", "sector ≤ capacity - (length >>> 9)", "sector ≤ capacity"),
     "virtio device: Err(DiffersAt("),
    ("rust", "a guest's sector that is one past the end of its part", REPLAY,
     edit("Odo/Extent/Impl.lean", "if sector < count then", "if sector ≤ count then"),
     "extent: Err(DiffersAt("),
    ("rust", "a disk that skips a sector where its next part begins", REPLAY,
     edit("rust/odo-core-extent/src/lib.rs", "Some(rest) => left = rest,", "Some(rest) => left = rest.saturating_add(1),"),
     "whole disks: Err(DiffersAt("),
    ("rust", "a write to the sector that the guest named and not to its own", DISK,
     edit(DISK_CODE, "let place = self.extents.locate_to_write(sector);",
          "let place = self.extents.locate_to_write(sector).map(|_| sector);"),
     "FAILED"),
    ("rust", "a guest that writes where it only reads", REPLAY,
     edit("Odo/Extent/Impl.lean", "access != 0 && write != 0", "access != 0 && write == 0"),
     "extent: Err(DiffersAt("),
    ("rust", "a change that is marked for another sector", REPLAY,
     edit("Odo/Extent/Impl.lean", "word ||| (1 <<< (sector &&& 63))", "word ||| (1 <<< (sector &&& 31))"),
     "extent: Err(DiffersAt("),
    ("rust", "a change to a shared system that the disk does not remember", DISK,
     edit(DISK_CODE, "        self.changes.add(sector);\n", ""),
     "what_is_written_to_a_shared_system_goes_elsewhere_and_is_forgotten ... FAILED"),
    ("rust", "a disk without room to remember every change", REPLAY,
     edit("rust/odo-core-extent/src/lib.rs", "words <= self.0.len()", "words > self.0.len()"),
     "whole disks: Err(DiffersAt("),
    ("rust", "a disk that asks for a sector to write as for one to read", DISK,
     edit(DISK_CODE, "locate_to_write(sector)", "locate(sector, &self.changes)"),
     "a_write_to_what_is_only_read_fails_and_a_read_does_not ... FAILED"),
    ("rust", "a validator that lets one machine's changes go where another reads", REPLAY,
     edit("Odo/Manifest/Impl.lean", "disjoint otherFrom otherTo first (first + count)", "true"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator that lets the parts of two machines overlap", REPLAY,
     edit("Odo/Manifest/Impl.lean", "decide (aEnd ≤ b)", "decide (aEnd ≤ b + 1)"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator loop that compares no part with the last", REPLAY,
     edit("rust/odo-core-manifest/src/disk.rs", "in a.saturating_add(1)..extents {",
          "in a.saturating_add(1)..extents.saturating_sub(1) {"),
     "left: Err(DiffersAt("),
    ("rust", "a disk served by a program that the machine's label does not reach", REPLAY,
     edit("Odo/Manifest/Impl.lean", "flowsTo label serverLabel && flowsTo serverLabel label",
          "flowsTo serverLabel label"),
     "manifest: Err(DiffersAt("),
    ("rust", "a failed read that a guest is told was filled", DISK,
     edit(DISK_CODE, "let whole = to.passed() == room;", "let whole = to.passed() <= room;"),
     "a_store_that_fails_midway_is_reported_and_nothing_is_promised ... FAILED"),
    ("rust", "a load that ignores its sign", REPLAY,
     edit(CORE, "moved ^^^ (moved >>> 1)", "moved ^^^ (moved >>> 2)"),
     "load: Err(DiffersAt("),
    ("rust", "a console that sends what is written to any register", REPLAY,
     edit("Odo/Console/Impl.lean", "if offset == 0 then 0x100", "if offset <= 0x18 then 0x100"),
     "console: Err(DiffersAt("),
    ("emulator", "an access to nothing that seems to work", BENCH,
     edit(MACHINE, "Err(_) => self.refuse(from)",
          "Err(_) => Reply::Resume { value: Some(0), advance }"),
     "guest: NOT a load from nothing aborts"),
    ("emulator", "a loaded value not fitted to its register", BENCH,
     edit(MACHINE, "Some(access.loaded(odo_core_console::read(place.offset())))",
          "Some(odo_core_console::read(place.offset()))"),
     "guest: NOT a signed load fills its register"),
    ("emulator", "a guest whose performance monitor does not trap", BENCH,
     edit("rust/odo-bench/src/hardware.rs", "0xe60 |", "0xe00 |"),
     "guest: NOT a performance monitor is undefined"),
    ("emulator", "an interrupt whose line dropped left on offer", BENCH,
     edit(OFFERS, "if self.distributor.takes_back(cpu, offer)? {",
          "if self.distributor.takes_back(cpu, offer)? && offer.interrupt == 0 {"),
     "guest: NOT a line that drops is taken back"),
    ("emulator", "a full processor that keeps its least urgent interrupt", BENCH,
     edit(OFFERS, "offer.priority > next.priority", "offer.priority < next.priority"),
     "guest: NOT and the most urgent comes first"),
    ("emulator", "a timer that asks for no turn", BENCH,
     edit(MACHINE, "{ timer.delay(count) };", "{ timer.delay(count).filter(|_| false) };"),
     "bench: the guest waits for nothing"),
    ("rust", "a device tree that names the console of a guest without one", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "skip (console has) 297 41 k", "skip (console has ||| 1) 297 41 k"),
     "device tree: Err(DiffersAt("),
    ("rust", "a device tree that has a guest without a console write to it", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "skip (console has) 65 7 (", "skip 1 65 7 ("),
     "device tree: Err(DiffersAt("),
    ("emulator", "a guest that the bench expects to end otherwise", BENCH,
     edit("rust/odo-bench/src/bare_metal.rs", "        &[&[End::Shutdown]],\n        &[&[End::Unclaimed]],",
          "        &[&[End::Reset]],\n        &[&[End::Unclaimed]],"),
     "bench: expected Some(Reset)"),
    ("rust", "a disk that does a request of any length", REPLAY,
     edit("Odo/VirtioDevice/Impl.lean", "length ≤ 4063232 && ", ""),
     "virtio device: Err(DiffersAt("),
    ("rust", "a disk that goes on after it moved as much as the longest request", DISK,
     edit(DISK_CODE, "if moved >= LONGEST_TRANSFER {", "if moved >= 4 * LONGEST_TRANSFER {"),
     "a_call_ends_once_it_moved_as_much_as_the_longest_request ... FAILED"),
    ("rust", "a guest that counts the time for which it was held", REPLAY,
     edit("Odo/Lifecycle/Impl.lean", "from_ + (now - since)", "from_ + (since - since)"),
     "lifecycle: Err(DiffersAt("),
    ("rust", "a guest that is started again as often as it ends", REPLAY,
     edit("Odo/Lifecycle/Impl.lean", "if granted == 0 then 2", "if granted == 7 then 2"),
     "lifecycle: Err(DiffersAt("),
    ("rust", "a guest that is started again though its manifest says no", REPLAY,
     edit("Odo/Lifecycle/Impl.lean", "restarted == 1 &&", "restarted ≤ 1 &&"),
     "lifecycle: Err(DiffersAt("),
    ("rust", "a life that takes nothing from its allowance", REPLAY,
     edit("rust/odo-core-lifecycle/src/lib.rs", "self.allowance.take(now, 1)", "{ self.allowance }.take(now, 1)"),
     "whole lives: Err(DiffersAt("),
    ("rust", "a timer that fires early once its guest was held", MONITOR,
     edit(MACHINE, "            timer.resumed(start);\n", "            timer.resumed(start / 2);\n"),
     "a_guest_that_was_held_counts_on_from_where_it_was ... FAILED"),
    ("emulator", "a guest whose time goes on while it is held", BENCH,
     edit("rust/odo-bench/src/bare_metal.rs", '                write!("cntvoff_el2", guest.life.origin());\n', ""),
     "guest: NOT time stands still while the guest is held"),
    ("emulator", "a guest that is held only if it leaves by itself", BENCH,
     edit("rust/odo-bench/src/bare_metal.rs", ".chain(wait).chain(pause).min();", ".chain(wait).chain(pause.filter(|_| false)).min();"),
     "guest: NOT a guest that never leaves is held"),
    ("emulator", "a monitor that is not told that its guest was held", BENCH,
     edit("rust/odo-bench/src/bare_metal.rs", "            guest.machine.resumed(guest.life.origin());\n", ""),
     "guest: NOT for the physical count too"),
    ("emulator", "a guest that is started again in the memory that it left", BENCH,
     edit("rust/odo-bench/src/bare_metal.rs", "        ram.fill(0);\n", ""),
     "guest: NOT no memory of its last life is left"),
    ("emulator", "sockets that keep the memory of a guest that is started again", LINUX_BESIDE,
     edit("rust/odo-bench/src/bare_metal.rs", "for device in Virtio::ALL {", "for device in Virtio::ALL.into_iter().take(7) {"),
     "bench: a device still uses guest 1's memory"),
    ("rust", "a watchdog that never says that its guest hangs", REPLAY,
     edit("Odo/Watchdog/Impl.lean", "then warned ||| 4 else warned", "then warned ||| 2 else warned"),
     "watchdog: Err(DiffersAt("),
    ("rust", "a watchdog whose second time begins when somebody looks", REPLAY,
     edit("Odo/Watchdog/Impl.lean", "then last + 1 + ticks else last", "then now + ticks else last"),
     "watchdog: Err(DiffersAt("),
    ("rust", "a watchdog that is petted where it only tells its kind", REPLAY,
     edit("rust/odo-core-watchdog/src/lib.rs", "write_status(offset, value, status)",
          "write_status(offset & 0x1000, value, status)"),
     "whole watchdogs: Err(DiffersAt("),
    ("rust", "a guest that saves itself after it hung", MONITOR,
     edit(MACHINE, "                if self.watchdog.hung() {\n                    return Reply::End(End::Hung);\n                }\n",
          ""),
     "a_guest_that_hangs_cannot_save_itself ... FAILED"),
    ("rust", "a monitor that has no turn when the watchdog's time is over", MONITOR,
     edit(MACHINE, "timer.into_iter().chain(watchdog).min()", "timer.or(None)"),
     "a_guest_that_does_not_pet_its_watchdog_is_warned_and_then_ends ... FAILED"),
    ("emulator", "a guest that hangs and is not ended", BENCH,
     edit(MACHINE, "        if self.watchdog.hung() {\n            return Ok(Turn::Ends(End::Hung));\n        }\n", ""),
     "guest: NOT a guest that hangs is ended"),
    ("emulator", "a Linux that restarts because it panicked and not because it was done", LINUX_ALONE,
     edit("rust/odo-bench/src/bin/odo-bench-init.rs", "        let end = if first_run {",
          "        check(\"planted\", !first_run);\n        let end = if first_run {"),
     "ended with 0, and 1 of 2 runs passed their checks"),
    ("emulator", "a disk that forgets what a guest wrote", LINUX_ALONE,
     edit("rust/odo-bench/src/disk.rs", "*self::sector(content, sector)? = *from;",
          "let _ = from;\n                self::sector(content, sector)?;"),
     "init: FAILED: the disk holds what was written"),
    ("emulator", "a write that failed and that the disk says it did", HOSTILE,
     edit(DISK_CODE, "        Err(Failed) => FAILED,\n", "        Err(Failed) => DONE,\n"),
     "disk: wrote something else than it is to, or status 0"),
    ("emulator", "a disk that promises more bytes than it wrote", HOSTILE,
     edit(DISK_CODE, "let whole = to.passed() == room;", "let whole = to.passed() <= room;"),
     "bytes and wrote 0 of"),
    ("emulator", "a disk that never tells its guest", HOSTILE,
     edit(DISK_CODE, "signal: self.queue.signal(rings),", "signal: self.queue.signal(rings) && most == 0,"),
     "disk: does not interrupt the driver"),
    ("emulator", "a disk that forgets that a guest has a sector of its own now", HOSTILE,
     edit(DISK_CODE, "        self.changes.add(sector);\n", ""),
     "disk: other sectors"),
    ("emulator", "a write that goes to the system that others start from", HOSTILE,
     edit(DISK_CODE, "self.extents.locate_to_write(sector)", "self.extents.locate(sector, &self.changes)"),
     "2| watcher: FAILED: word 0 of sector"),
    ("emulator", "a disk that does a request of any length", HOSTILE,
     edit("Odo/VirtioDevice/Impl.lean", "length ≤ 4063232 && ", ""),
     "disks: moved sectors for a longer request than any may be"),
    ("emulator", "a device that uses memory after its reset", HOSTILE,
     edit("rust/odo-monitor/src/virtio.rs", "                backends.release(device);\n                self.transport.released();",
          "                self.transport.released();"),
     "did not happen: [HostileJudge.Expected.release"),
    ("emulator", "an access to nothing that a hostile guest sees work", HOSTILE,
     edit(MACHINE, "Err(_) => self.refuse(from)",
          "Err(_) => Reply::Resume { value: Some(0), advance }"),
     "answered [0, 1, 0, 4], and not"),
    ("emulator", "an interrupt that a hostile guest's two processors hold", HOSTILE,
     edit(OFFERS, "offer.interrupt >= FIRST_SHARED", "offer.interrupt > INTERRUPTS"),
     ": offers ["),
    ("emulator", "a processor that nobody calls when it is sent an interrupt", HOSTILE,
     edit(OFFERS, "if self.distributor.is_sent(cpu)? {", "if self.distributor.is_sent(cpu)? && cpu.raw() > 9 {"),
     "is due: false, and not true"),
    ("emulator", "a feature that a hostile guest is not to find", HOSTILE,
     edit(MACHINE, "register.view(from.identification(register))", "from.identification(register)"),
     "answered [0, 1, "),
    ("emulator", "a clock that cannot be set", HOSTILE,
     edit(MACHINE, "                    self.clock\n                        .write(place.offset(), from.operand(), from.time());\n",
          "                    let _ = from.time();\n"),
     "answered [0, 1, "),
    ("emulator", "a watchdog that warns nobody", HOSTILE,
     edit(MACHINE, "(WATCHDOG_INTERRUPT, self.watchdog.warns())", "(WATCHDOG_INTERRUPT, false)"),
     "not offered 41"),
    ("emulator", "a picture that is drawn from the first piece of its memory alone", HOSTILE,
     edit("rust/odo-screen/src/lib.rs", "        self.kept = later;\n", "        let _ = later;\n"),
     "screen: copied "),
    ("emulator", "a keyboard that does not say what it lost", HOSTILE,
     edit("rust/odo-input/src/lib.rs", "        self.open = false;\n        self.lost = true;\n", "        self.open = false;\n"),
     ": told of "),
    ("emulator", "random numbers that come twice", HOSTILE,
     edit("rust/odo-entropy/src/lib.rs", "supply.pass(count);", "supply.pass(count / 2);"),
     "entropy: gave other numbers than the next"),
    ("emulator", "a console that gives a text twice", HOSTILE,
     edit("rust/odo-terminal/src/lib.rs", "typed.pass(usize::try_from(written).unwrap_or(usize::MAX));",
          "typed.pass(usize::try_from(written / 2).unwrap_or(usize::MAX));"),
     "terminal: gave "),
    ("emulator", "a packet to nobody that is not answered", HOSTILE,
     edit(SOCKET_CODE, "sender.reset(&sending.header).unwrap_or(Step::Broken(from))", "sender.finish()"),
     "sockets: lost a packet of the guest beside"),
    ("emulator", "an answer that wants room for data", HOSTILE,
     edit(SOCKET_CODE, "room(&queue.chain, 0)?;", "room(&queue.chain, 1)?;"),
     "sockets: says that the driver is broken, and it is not"),
    ("emulator", "a packet whose data begins again in each piece", HOSTILE,
     edit(SOCKET_CODE, "sending.passed.saturating_add(HEADER_LENGTH.into())", "u64::from(HEADER_LENGTH)"),
     "sockets: "),
    ("emulator", "a console that brings what nobody typed", LINUX_ALONE,
     edit("rust/odo-bench/src/terminal.rs", "typed.add(!byte)", "typed.add(!byte | 1)"),
     "init: FAILED: what is typed at the console comes, all of it"),
    ("emulator", "a guest that reads nothing and keeps a person from leaving it", SHARED_CONSOLE,
     edit("rust/odo-bench/src/terminal.rs", "let Some(byte) = self.serial.get() else {",
          "let Some(byte) = self.serial.get().filter(|_| self.typed.iter().all(|typed| typed.end < ROOM)) else {"),
     "shared console: '0| Press the digit"),
    ("emulator", "text that is typed for one guest and reaches another", SHARED_CONSOLE,
     edit("rust/odo-bench/src/terminal.rs", "self.typed.get_mut(usize::try_from(to.raw()).ok()?)",
          "self.typed.get_mut(usize::try_from(to.raw()).ok()?.min(1))"),
     "shared console: "),
    ("emulator", "a guest whose last row nobody ends", SHARED_CONSOLE,
     edit("rust/odo-bench/src/terminal.rs", "shared.console.end(self.machine, |text| serial.write(text));", "let _ = serial;"),
     "shared console: "),
    ("emulator", "random numbers that come faster than they may", LINUX_ALONE,
     edit("rust/odo-bench/src/entropy.rs", "Rate::new(cost,", "Rate::new(cost / 16,"),
     "init: FAILED: and no faster than they may"),
    ("emulator", "a clock that is wrong by a day", BENCH,
     edit("rust/odo-bench/src/hardware.rs", "load(CLOCK).into()", "u64::from(load(CLOCK)) + 86_400"),
     "guest: NOT the clock has the machine's time"),
    ("rust", "a device that is not told to let go of a guest's memory", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "                backends.release(device);\n                self.transport.released();",
          "                self.transport.released();"),
     "a_reset_or_a_disabled_queue_is_let_go_of_once ... FAILED"),
    ("rust", "an interrupt from another processor that never arrives", MONITOR,
     edit(OFFERS, "        self.distributor.receive(cpu)\n", "        Ok(())\n"),
     "a_processor_interrupts_another_and_no_sending_is_lost ... FAILED"),
    ("rust", "an interrupt that two processors hold", MONITOR,
     edit(OFFERS, "offer.interrupt >= FIRST_SHARED", "offer.interrupt > INTERRUPTS"),
     "an_interrupt_that_moves_is_never_with_two_processors ... FAILED"),
    ("emulator", "processors that all have one number", LINUX_ALONE,
     edit("rust/odo-bench/src/hardware.rs", "1 << 31 | u64::from(cpu)", "1 << 31 | u64::from(cpu / 4)"),
     "init: FAILED: each has its own number"),
    ("rust", "a kernel in the memory that the devices share", MONITOR,
     edit("rust/odo-monitor/src/start.rs", "devices.pools_end();", "RAM_BASE;"),
     "nothing_the_guest_starts_from_is_in_a_pool ... FAILED"),
    ("rust", "a disk's pool that the device tree puts elsewhere", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "k == 172 then 0x40", "k == 172 then 0x41"),
     "device tree: Err(DiffersAt("),
    ("rust", "a window's pool of another size than the guest's", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "else if k == 522 then window %", "else if k == 522 then (window + ram) %"),
     "device tree: Err(DiffersAt("),
    ("rust", "a screen whose queues may be in the disk's pool", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "=> devices.window_pool(),", "=> devices.disk_pool(),"),
     "a_device_of_the_window_is_confined_to_the_windows_pool ... FAILED"),
    ("rust", "a network device whose queues may be in the disk's pool", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "=> devices.network_pool(),", "=> devices.disk_pool(),"),
     "a_small_device_is_confined_to_its_own_pool ... FAILED"),
    ("rust", "a console whose queues may be where random numbers go", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "=> devices.terminal_pool(),", "=> devices.entropy_pool(),"),
     "a_small_device_is_confined_to_its_own_pool ... FAILED"),
    ("rust", "a console's pool that the device tree puts elsewhere", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "k == 216 then 0x40a0", "k == 216 then 0x40c0"),
     "device tree: Err(DiffersAt("),
    ("rust", "a validator that lets others share where random numbers go", REPLAY,
     edit("Odo/Manifest/Impl.lean", "(offset == 0xc00000 && flags &&& 128 == 128 &&", "(offset == 0xc00000 &&"),
     "manifest: Err(DiffersAt("),
    ("rust", "a network device's pool that the device tree puts elsewhere", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "k == 202 then 0x4080", "k == 202 then 0x40a0"),
     "device tree: Err(DiffersAt("),
    ("rust", "a manifest whose window is beside a common pool", REPLAY,
     edit("Odo/Manifest/Impl.lean", "served flags address && pictures == 0 &&\n",
          "served flags address &&\n"),
     "manifest: Err(DiffersAt("),
    ("rust", "a firmware that is told of less than the whole common pool", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "else if k == 13 then common %", "else if k == 13 then (common - 4096) %"),
     "device tree: Err(DiffersAt("),
    ("rust", "a disk that names a pool of its own and not the common one", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "else if k == 662 then if common == 0 then 2 else 6",
          "else if k == 662 then 2"),
     "device tree: Err(DiffersAt("),
    ("rust", "devices that reach past their common pool", MONITOR,
     edit("rust/odo-core-device-tree/src/lib.rs", "            (self.common_start(), self.common)",
          "            (self.common_start(), self.common.saturating_add(4096))"),
     "devices_with_a_common_pool_reach_all_of_it_and_nothing_else ... FAILED"),
    ("rust", "a common pool that is where the firmware's variables go", MONITOR,
     edit("rust/odo-core-device-tree/src/lib.rs", "            (self.common_start(), self.common)",
          "            (RAM_BASE, self.common)"),
     "the_disk_for_variables_shares_its_pool_with_no_other_device ... FAILED"),
    ("rust", "a disk for variables whose queue may be in the disk's pool", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "=> devices.variables_pool(),", "=> devices.disk_pool(),"),
     "a_small_device_is_confined_to_its_own_pool ... FAILED"),
    ("rust", "a disk for variables that says how large the other is", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "blocks(capacity.variables)", "blocks(capacity.disk)"),
     "each_disk_says_its_own_size ... FAILED"),
    ("rust", "a pool for variables that the device tree puts elsewhere", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "else if k == 584 then if common == 0 then 0x41000000",
          "else if k == 584 then if common == 0 then 0x40000000"),
     "device tree: Err(DiffersAt("),
    ("rust", "a disk for variables that the operating system is not told to leave alone", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "k == 478 then 0x7276656400000000", "k == 478 then 0x7276656500000000"),
     "device tree: Err(DiffersAt("),
    ("rust", "a validator that lets others share where variables go", REPLAY,
     edit("Odo/Manifest/Impl.lean", "0x1000000) && variables flags &&", "0x1000000) &&"),
     "manifest: Err(DiffersAt("),
    ("rust", "a validator that lets a disk for variables be too small", REPLAY,
     edit("Odo/Manifest/Impl.lean", "decide (2048 ≤ count)", "decide (2047 ≤ count)"),
     "manifest: Err(DiffersAt("),
    ("rust", "a disk that is made of the variables' sectors too", REPLAY,
     edit("rust/odo-core-manifest/src/disk.rs", "*usage == disk.usage()", "*usage >= disk.usage()"),
     "left: Err(DiffersAt("),
    ("rust", "a frame that goes where none may flow", REPLAY,
     edit("Odo/Switch/Impl.lean", "(flows >>> j) &&& 1 == 1", "(flows >>> j) &&& 1 ≤ 1"),
     "switch: Err(DiffersAt("),
    ("rust", "a frame sent back to its sender", REPLAY,
     edit("Odo/Switch/Impl.lean", "if i != j &&", "if i ≤ 64 &&"),
     "switch: Err(DiffersAt("),
    ("rust", "a switch that asks about the wrong port's address", REPLAY,
     edit("rust/odo-core-switch/src/lib.rs", "                port.address.raw(),\n                destination.raw(),",
          "                destination.raw(),\n                destination.raw(),"),
     "whole switches: Err(DiffersAt("),
    ("rust", "a frame sent though it asks for a sum", REPLAY,
     edit("Odo/VirtioDevice/Impl.lean", "header &&& 0xffff != 0", "header &&& 0xff00 != 0"),
     "virtio device: Err(DiffersAt("),
    ("rust", "a frame written past the buffers for it", REPLAY,
     edit("Odo/VirtioDevice/Impl.lean", "length ≤ writable - 12 then", "length ≤ writable then"),
     "virtio device: Err(DiffersAt("),
    ("rust", "a frame longer than the guest is told it is", NETWORK,
     edit("rust/odo-network/src/lib.rs", "    to.write(memory, &RECEIVED);\n    to.write(memory, frame);\n    u32::try_from(to.passed())",
          "    to.write(memory, &RECEIVED);\n    let header = to.passed();\n    to.write(memory, frame);\n    u32::try_from(to.passed().saturating_sub(header))"),
     "frames_come_in_order_behind_a_header ... FAILED"),
    ("rust", "a clock that a guest sets by writing to the time", REPLAY,
     edit("Odo/Clock/Impl.lean", "if offset == 8 then", "if offset ≤ 8 then"),
     "clock: Err(DiffersAt("),
    ("rust", "a guest that is given more than its allowance", REPLAY,
     edit("Odo/Allowance/Impl.lean", "then (burst - owed) / cost", "then burst / cost"),
     "allowance: Err(DiffersAt("),
    ("rust", "an allowance that forgets what was taken", REPLAY,
     edit("rust/odo-core-allowance/src/lib.rs", "after(now, self.whole, granted, cost)",
          "after(now, self.whole, granted.min(1), cost)"),
     "whole allowances: Err(DiffersAt("),
    ("rust", "random bytes that two guests get", ENTROPY,
     edit("rust/odo-entropy/src/lib.rs", "            supply.pass(count);\n", ""),
     "each_byte_is_given_once ... FAILED"),
    ("rust", "a guest whose random bytes are not counted", ENTROPY,
     edit("rust/odo-entropy/src/lib.rs", "allowance.take(now, left.min(there))",
          "allowance.take(now, 1).max(left.min(there))"),
     "a_greedy_guest_gets_its_allowance_and_waits ... FAILED"),
    ("rust", "rows that were not shown and that nobody is told of", CONSOLE,
     edit("rust/odo-console/src/lib.rs", "                self.say_missed(&mut send);\n", ""),
     "a_person_goes_from_one_machine_to_another ... FAILED"),
    ("rust", "long rows that are missing from the count of what was not shown", CONSOLE,
     edit("rust/odo-core-multiplexer/src/lib.rs", "full && self.finish(number, true, &mut send);",
          "full && self.finish(number, true, &mut send) && false;"),
     "every_row_that_was_not_shown_is_counted ... FAILED"),
    ("rust", "random bytes in a buffer that is given back too soon", ENTROPY,
     edit("rust/odo-entropy/src/lib.rs", "if self.filled >= room {", "if self.filled > 0 {"),
     "a_buffer_that_is_filled_in_pieces_is_whole ... FAILED"),
    ("rust", "typed text that is lost where it does not fit", TERMINAL,
     edit("rust/odo-terminal/src/lib.rs", "typed.pass(usize::try_from(written).unwrap_or(usize::MAX));",
          "typed.pass(typed.waiting().len());"),
     "what_is_typed_fills_the_buffers_and_the_rest_waits ... FAILED"),
    ("rust", "a guest whose one line of text never ends", TERMINAL,
     edit("rust/odo-terminal/src/lib.rs", "size.min(LONGEST_TEXT)", "size"),
     "a_chain_without_end_gives_no_more_than_the_longest_text ... FAILED"),
    ("rust", "a full inbox that loses what waits and not what comes", SWITCH,
     edit("rust/odo-switch/src/lib.rs", "        if self.count >= F {\n            return;\n",
          "        if self.count >= F {\n            self.pass();\n"),
     "a_full_inbox_loses_what_comes_and_the_sender_learns_nothing ... FAILED"),
    ("rust", "a packet that says another machine sent it", REPLAY,
     edit("Odo/Socket/Impl.lean", "source != own + 3 ||", "source < own + 3 ||"),
     "socket: Err(DiffersAt("),
    ("rust", "a packet to a machine that its sender does not reach", REPLAY,
     edit("Odo/Socket/Impl.lean", "(reach >>> (destination - 3)) &&& 1 == 1 then", "reach >>> (destination - 3) != 0 then"),
     "socket: Err(DiffersAt("),
    ("rust", "a reset that says how much its sender takes", REPLAY,
     edit("rust/odo-core-socket/src/lib.rs", "self.given(1, 0)", "self.given(0, 0)"),
     "whole packets: Err(DiffersAt("),
    ("rust", "a stream whose second piece repeats its first", SOCKETS,
     edit("rust/odo-socket/src/lib.rs", "    from.skip(after);\n", "    from.skip(after.min(HEADER_LENGTH.into()));\n"),
     "a_stream_goes_both_ways_whole_and_in_order ... FAILED"),
    ("rust", "a packet that is lost with the guest that it is for", SOCKETS,
     edit("rust/odo-socket/src/lib.rs", ".is_some_and(|guest| guest.incoming.is_some())",
          ".is_none_or(|guest| guest.incoming.is_some())"),
     "a_guest_that_goes_away_resets_what_was_for_it ... FAILED"),
    ("rust", "a receiver whose broken driver costs its sender the device", SOCKETS,
     edit("rust/odo-socket/src/lib.rs", ".unwrap_or(Step::Broken(to))", ".unwrap_or(Step::Broken(from))"),
     "whoever_breaks_a_rule_is_let_go_alone ... FAILED"),
    ("rust", "a guest that takes nothing and is waited for each time", SOCKETS,
     edit("rust/odo-socket/src/lib.rs", "let since = *receiver.awaited.get_or_insert(now);",
          "let since = receiver.awaited.take().unwrap_or(now);"),
     "a_guest_that_takes_nothing_is_waited_for_once ... FAILED"),
    ("emulator", "sockets that wait for a guest for as long as it hangs", LINUX_BESIDE,
     edit("rust/odo-bench/src/sockets.rs", "const PATIENCE: u64 = 5;", "const PATIENCE: u64 = 500;"),
     "a stream to a guest that hangs ends only when that is started again"),
    ("rust", "sockets whose queues may be in the disk's pool", MONITOR,
     edit("rust/odo-monitor/src/virtio.rs", "=> devices.socket_pool(),", "=> devices.disk_pool(),"),
     "a_small_device_is_confined_to_its_own_pool ... FAILED"),
    ("rust", "sockets' pool that the device tree puts elsewhere", REPLAY,
     edit("Odo/DeviceTree/Impl.lean", "k == 245 then 0x40e0", "k == 245 then 0x40c0"),
     "device tree: Err(DiffersAt("),
    ("rust", "a validator that lets others share where packets go", REPLAY,
     edit("Odo/Manifest/Impl.lean", "(offset == 0xe00000 && flags &&& 256 == 256 &&", "(offset == 0xe00000 &&"),
     "manifest: Err(DiffersAt("),
    ("rust", "sockets to a machine that may not answer", REPLAY,
     edit("rust/odo-core-manifest/src/plan.rs", "flows(machine, *other) && flows(*other, machine)", "flows(machine, *other)"),
     "Err(DiffersAt("),
    ("emulator", "a guest that waits for whoever is not there", LINUX_BESIDE,
     edit("rust/odo-socket/src/lib.rs", "sender.reset(&sending.header).unwrap_or(Step::Broken(from)),", "sender.finish(),"),
     "init: FAILED: a connection to nobody is refused at once"),
    ("emulator", "a guest that speaks under another's address", LINUX_BESIDE,
     edit("Odo/Switch/Impl.lean", "source == own &&", "own ≤ 0xffffffffffff && source ≤ 0xffffffffffff &&"),
     "init: FAILED: no frame comes under a false address"),
    ("emulator", "a network device whose address is not the switch's", LINUX_BESIDE,
     edit(BOARD, "plan.address.to_le_bytes();", "(plan.address ^ 3 << 40).to_le_bytes();"),
     "init: FAILED: the network device has its address"),
    ("rust", "a keyboard that says keys it does not have", REPLAY,
     edit("Odo/VirtioInput/Impl.lean", "code - 1 < 248", "code - 1 < 249"),
     "input devices: Err(DiffersAt("),
    ("rust", "a picture attached to pieces that the request does not hold", SCREEN,
     edit("rust/odo-screen/src/lib.rs", "self.left.checked_sub(16)?", "self.left.saturating_sub(16)"),
     "memory_outside_the_pool_or_missing_is_not_attached ... FAILED"),
    ("rust", "a guest that is never told a key went up while it did not listen", INPUT,
     edit("rust/odo-input/src/lib.rs", "told.settle(&held,", "told.settle(&told,"),
     "a_guest_that_does_not_listen_is_told_what_is_so_in_the_end ... FAILED"),
    ("emulator", "a screen that shows each piece from its beginning", LINUX_ALONE,
     edit("rust/odo-bench/src/desktop.rs", "run.piece.offset() + run.from", "run.piece.offset()"),
     "a guest's window did not show both pictures"),
    ("emulator", "a pointer that is told nothing", LINUX_ALONE,
     edit("rust/odo-bench/src/desktop.rs", "            .zip([Virtio::Keyboard, Virtio::Pointer])\n",
          "            .zip([Virtio::Keyboard, Virtio::Pointer])\n            .take(1)\n"),
     "init: FAILED: so does the pointer"),
    ("emulator", "a guest that hears what is typed for the one beside it", LINUX_BESIDE,
     edit("rust/odo-bench/src/workplace.rs", "said.to == Some(name(*n))", "said.to.is_some_and(|to| to >= name(*n))"),
     "init: FAILED: the keyboard says what it is to say"),
    ("emulator", "a window that shows another guest's picture", LINUX_BESIDE,
     edit("rust/odo-bench/src/workplace.rs", "find(|(n, _)| name(*n) == machine)", "find(|(n, _)| name(*n) <= machine)"),
     "bench: the screen is wrong at"),
    ("emulator", "a stack of the bench that is too small", BENCH,
     edit("rust/odo-bench/src/hardware.rs", "const STACK: u64 = 1 << 20;", "const STACK: u64 = 1 << 18;"),
     "bench: the stack of processor 0 is full"),
    ("emulator", "two guests with one disk", LINUX_BESIDE,
     edit("rust/odo-bench/src/described.rs", "manifest.parts(machine, disk)", "manifest.parts(machine.min(0), disk)"),
     "init: FAILED: the disk holds what"),
    ("emulator", "a part that two guests read and one of them can write", LINUX_BESIDE,
     edit("rust/odo-bench/src/described.rs", "access: part.access,", "access: 0,"),
     # That it can be written is seen by the one that writes, or first by the other.
     "init: FAILED: "),
    ("emulator", "a guest that starts again with what it changed of a shared system", LINUX_BESIDE,
     edit("rust/odo-bench/src/bare_metal.rs", "    served.disk.start_fresh();\n", ""),
     "init: FAILED: a part that others start from too holds what it came with"),
    ("rust", "a bar in a guest's color while Odo hears the keyboard", COMPOSITOR,
     edit("rust/odo-compositor/src/lib.rs", "line.fill(BAR);", "line.fill(self.looks.first().map_or(BAR, |look| look.color));"),
     "FAILED"),
    ("rust", "a frame without its machine's name", COMPOSITOR,
     edit("rust/odo-compositor/src/lib.rs", "write(&look.name, down, left, x,", "write(&[0; 16], down, left, x,"),
     "FAILED"),
    ("rust", "a machine told of a pointer that is not on its picture", SEAT,
     edit("rust/odo-seat/src/lib.rs", "if is_pointers && !inside {", "if is_pointers && !inside && self.focus().is_none() {"),
     "FAILED"),
    ("rust", "a click that chooses the window behind", SEAT,
     edit("rust/odo-seat/src/lib.rs", "            self.choose(machine, say);\n        }\n    }\n",
          "            self.choose(VmId::new(1), say);\n            let _ = machine;\n        }\n    }\n"),
     "FAILED"),
    ("emulator", "a Linux package that is not the pinned one", LINUX_FETCH,
     edit(LINUX_PIN, "5a61cf403a471cde", "0" * 16), "and not the pinned one"),
    ("emulator", "a Linux package from elsewhere", LINUX_FETCH,
     edit(LINUX_PIN, '"kernel": {\n    "package": "https://snapshot.ubuntu.com',
          '"kernel": {\n    "package": "https://snapshot.example.invalid'),
     "linux guest: linux.json: wrong kernel.package"),
    ("rust", "a core's raw function called around its Rust face", SERVING,
     append(START, "\n/// Planted.\npub fn planted() -> u64 {\n"
            "    odo_core_message::linked::odo_core_message_detail(0)\n}\n"),
     "module `linked` is private"),
    ("rust", "a program that sends without the right to write", SERVING,
     edit("rust/odo-rt/examples/serving.rs", "Console::new(Cap::<_, ReadWrite>",
          "Console::new(Cap::<_, sele4n_sys::cap::ReadOnly>"),
     "a sender must be able to write"),
    ("rust", "shared memory accessed past its end", MIRI,
     edit("rust/odo-rt/src/shared.rs", "if end > self.bytes {", "if offset > self.bytes {"),
     "Undefined Behavior"),
]


RUST_ROOM = tempfile.TemporaryDirectory(prefix="odo-gates-")


# The lanes that build the Rust.  `emulator` has the gates that run something under QEMU.
RUST_LANES = {"rust", "emulator"}
RUST_TREES = {lane: queue.SimpleQueue() for lane in RUST_LANES}


def copy_tree(dest: pathlib.Path, lane: str) -> None:
    listed = subprocess.run(
        ["git", "ls-files", "-z", "-co", "--exclude-standard"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout.split("\0")
    for name in filter(None, listed):
        if (ROOT / name).is_file():
            (dest / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, dest / name)
    subprocess.run(["git", "init", "-q"], cwd=dest, check=True)
    if lane in RUST_LANES:
        # What `restore` goes back to.
        subprocess.run(["git", "add", "-A"], cwd=dest, check=True)
        subprocess.run(["git", "-c", "user.name=gates", "-c", "user.email=gates@invalid",
                        "-c", "commit.gpgsign=false", "commit", "-q", "--no-verify", "-m", "tree"],
                       cwd=dest, check=True)
    if lane != "hygiene":
        # The fetched kernel is shared read-only: it is already built.
        shutil.copytree(ROOT / ".lake/build", dest / ".lake/build")
        (dest / ".lake/packages").symlink_to(ROOT / ".lake/packages")
    if lane == "emulator":
        # Fetched once, below, and not for each case.
        for package in LINUX_PACKAGES:
            (dest / package).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / package, dest / package)


def restore(tree: pathlib.Path) -> None:
    """Undoes a case's change.  What Git writes back is newer than what was built from the change, so
    Cargo builds it again, and Lake compares hashes.  What was built from the rest stays."""
    subprocess.run(["git", "reset", "-q", "--hard"], cwd=tree, check=True)
    subprocess.run(["git", "clean", "-q", "-fd"], cwd=tree, check=True)


@contextlib.contextmanager
def tree_for(lane: str):
    """A copy of the repository for one case.  A build of all the Rust takes longer than most cases, so
    those of its lanes take turns in a few copies."""
    if lane in RUST_LANES:
        trees = RUST_TREES[lane]
        try:
            tree = trees.get_nowait()
        except queue.Empty:
            tree = pathlib.Path(tempfile.mkdtemp(prefix="odo-gate-", dir=RUST_ROOM.name))
            copy_tree(tree, lane)
        # Not given back if this fails: the next case then makes a new one.
        yield tree
        restore(tree)
        trees.put(tree)
        return
    with tempfile.TemporaryDirectory(prefix="odo-gate-") as tmp:
        tree = pathlib.Path(tmp) / "tree"
        tree.mkdir()
        copy_tree(tree, lane)
        yield tree


def run_case(case) -> str | None:
    lane, _, gate, change, expected = case
    with tree_for(lane) as tree:
        if change is not None:
            change(tree)
        cwd = tree / "rust" if gate[0] == "cargo" else tree
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        done = subprocess.run(
            gate, cwd=cwd, env=env, capture_output=True, text=True, check=False
        )
    # Lean wraps long messages; compare with runs of whitespace collapsed.
    output = re.sub(r"\s+", " ", done.stdout + done.stderr)
    if change is None or not expected:
        return None if done.returncode == 0 else f"fails on a tree it must accept:\n{output[-2000:]}"
    if done.returncode == 0:
        return "the gate passed"
    if expected not in output:
        return f"failed without {expected!r}:\n{output[-2000:]}"
    return None


def main() -> int:
    lanes = {"hygiene", "lean"} | RUST_LANES
    if len(sys.argv) > 2 or not set(sys.argv[1:]) <= lanes:
        print(__doc__, file=sys.stderr)
        return 2
    wanted = set(sys.argv[1:]) or lanes
    if wanted != {"hygiene"}:
        subprocess.run([*BUILD], cwd=ROOT, check=True, capture_output=True)
    if "lean" in wanted:
        subprocess.run([*AUDIT], cwd=ROOT, check=True, capture_output=True)
    if "emulator" in wanted:
        subprocess.run([*LINUX_FETCH], cwd=ROOT, check=True)
    cases = [c for c in CASES if c[0] in wanted]
    gates = {(c[0], tuple(c[2])) for c in cases}
    cases += [(lane, "unchanged tree", list(gate), None, "")
              for lane, gate in sorted(gates) if list(gate) != SAVED_METADATA]
    failures = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        for case, problem in zip(cases, pool.map(run_case, cases)):
            print(f"  {'FAIL' if problem else 'ok'}  {case[1]}: {' '.join(case[2])}")
            if problem:
                failures += 1
                print(f"        {problem}", file=sys.stderr)
    print(f"gate tests: {len(cases) - failures} of {len(cases)} as expected")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
