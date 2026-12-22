#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Show that every gate fails on a change that breaks what it checks.

    scripts/test_gates.py [hygiene|lean|rust]      # one lane, or all

Each case copies the working tree, applies one change, runs one gate and
requires it to fail *with the diagnostic for that change*: a gate that fails
for another reason proves nothing.  Every gate is also run on an unchanged
copy and must pass.  Changes keep the token a scanner might look for and break
the relation behind it.  The working tree is never modified.
"""

import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

VERSION = ["python3", "scripts/version_sync.py", "check"]
DEPENDENCIES = ["python3", "scripts/check_dependency_policy.py"]
NAMES = ["python3", "scripts/check_identifier_naming.py"]
BUILD = ["lake", "build"]
AUDIT = ["lake", "build", "OdoAudit"]
MODULES = ["lake", "lean", "tests/ModuleAudit.lean"]
LEAN_FIXTURE = ["lake", "exe", "guestmem_conformance"]
CARGO_BUILD = ["cargo", "build", "--workspace", "--locked"]
CARGO_TEST = ["cargo", "test", "--locked", "-p", "odo-core-guestmem", "--test", "conformance"]
SPEC = "Odo/Spec/GuestMem.lean"
MODEL = "Odo/Extracted/GuestMem.lean"
CORE = "rust/odo-core-guestmem/src/lib.rs"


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


def outside_crate(tree):
    outside = tree.parent / "outside"
    create("Cargo.toml", '[package]\nname = "outside"\nversion = "0.0.0"\n[workspace]\n')(outside)
    create("src/lib.rs", "")(outside)
    edit(
        "rust/odo-types/Cargo.toml",
        "[dependencies]\n",
        '[dependencies]\noutside = { path = "../../../outside" }\n',
    )(tree)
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


def extra_package(packages):
    packages.append({**packages[0], "name": "batteries", "url": "https://example.invalid/b"})


def move_pin(packages):
    packages[0]["rev"] = packages[0]["inputRev"] = "0" * 40


PLANTED = "/-- Planted. -/\n"
MODULE_DOC = "\n/-! Planted. -/\n"

# (lane, what is broken, gate, change, diagnostic expected in the output)
CASES = [
    ("hygiene", "one version site differs", VERSION,
     edit("docs/spec/ODO_SPEC.md", "**Version:** `", "**Version:** `9"), "ODO_SPEC.md: 9"),
    ("hygiene", "a crate from outside the tree", DEPENDENCIES,
     outside_crate, "outside: path dependency outside the workspace"),
    ("hygiene", "a second Lake package", DEPENDENCIES,
     lake_manifest(extra_package), "'batteries': not the seLe4n repository"),
    ("hygiene", "Cargo and Lake pin different kernels", DEPENDENCIES,
     lake_manifest(move_pin), "seLe4n pinned to 2 commits"),
    ("hygiene", "a plan code in a file name", [*NAMES, "paths"],
     create("scripts/vm3_helper.sh", ""), "scripts/vm3_helper.sh"),

    ("lean", "a declared axiom", AUDIT,
     append(SPEC, f"\n{PLANTED}axiom planted : 1 = 2\n"), "planted is an axiom declaration"),
    ("lean", "a sorry with its warning silenced", AUDIT,
     append(SPEC, "\nset_option warningAsError false in\n"
            f"{PLANTED}theorem planted : 1 = 2 := sorry\n"), "planted depends on sorryAx"),
    ("lean", "a native_decide proof", AUDIT,
     append(SPEC, f"\n{PLANTED}theorem planted : 2 ^ 10 = 1024 := by native_decide\n"),
     "planted depends on "),
    ("lean", "a cited theorem weakened", AUDIT,
     edit("Odo/Refinement/GuestMem.lean", "m'.regions.length ≤ m.cap :=",
          "m'.regions.length ≤ m.cap + 1 :="), "tests/TheoremSurface.lean"),
    ("lean", "a specification importing the kernel", MODULES,
     edit(SPEC, "import Odo.Prelude\n", "import Odo.Prelude\nimport SeLe4n.Prelude\n"),
     "Odo.Spec.GuestMem: reaches seLe4n outside Odo.System"),
    ("lean", "a proof reaching the kernel through another module", MODULES,
     edit("Odo/Refinement/GuestMem.lean", "import Odo.Extracted.GuestMem\n",
          "import Odo.Extracted.GuestMem\nimport Odo.System\n"),
     "Odo.Refinement.GuestMem: reaches seLe4n outside Odo.System"),
    ("lean", "a specification importing a refinement", MODULES,
     both(create("Odo/Spec/Planted.lean", "import Odo.Refinement.GuestMem\n" + MODULE_DOC),
          edit("Odo.lean", "import Odo.Prelude\n", "import Odo.Prelude\nimport Odo.Spec.Planted\n")),
     "Odo.Spec.Planted: imports Odo.Refinement.GuestMem from a higher layer"),
    ("lean", "a module in no layer", MODULES,
     both(create("Odo/Planted.lean", MODULE_DOC),
          edit("Odo.lean", "import Odo.Prelude\n", "import Odo.Prelude\nimport Odo.Planted\n")),
     "Odo.Planted: in no known layer"),
    ("lean", "a module nothing imports", MODULES,
     create("Odo/Spec/Planted.lean", MODULE_DOC), "Planted.lean: not imported"),
    ("lean", "a plan code in a Lean name", [*NAMES, "lean"],
     append(SPEC, f"\n{PLANTED}def vm3Planted : Nat := 0\n"), "vm3Planted"),
    # The refinement proof covers successful inserts; the fixture covers which
    # refusal is given.
    ("lean", "the model gives another refusal than the core", LEAN_FIXTURE,
     edit(MODEL, "then .error .overlap", "then .error .notFound"), "guestmem conformance FAILED"),

    ("rust", "a plan code in a private field", [*NAMES, "rust"],
     edit("rust/odo-types/src/ids.rs", "pub struct VmId(u32);",
          "pub struct VmId(u32);\nstruct Planted { vm3_field: u32 }"), "vm3_field"),
    ("rust", "a plan code in a target-only item", [*NAMES, "rust"],
     append("rust/odo-vmm/src/main.rs", '\n#[cfg(target_os = "none")]\nfn vm3_planted() {}\n'),
     "vm3_planted"),
    ("rust", "unsafe code outside the runtime", CARGO_BUILD,
     append("rust/odo-vmm/src/main.rs", "\nunsafe fn planted() {}\n"),
     "declaration of an `unsafe` function"),
    ("rust", "the core checks capacity before overlap", CARGO_TEST,
     edit(CORE, "        if self.iter().any(|r| r.overlaps(&region)) {",
          "        if self.count >= N {\n            return Err(OdoError::CapacityExhausted);\n"
          "        }\n        if self.iter().any(|r| r.overlaps(&region)) {"), "fixture line"),
]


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
    if lane == "lean":
        # The fetched kernel is shared read-only: it is already built.
        shutil.copytree(ROOT / ".lake/build", dest / ".lake/build")
        (dest / ".lake/packages").symlink_to(ROOT / ".lake/packages")


def run_case(case) -> str | None:
    lane, what, gate, change, expected = case
    with tempfile.TemporaryDirectory(prefix="odo-gate-") as tmp:
        tree = pathlib.Path(tmp) / "tree"
        tree.mkdir()
        copy_tree(tree, lane)
        if change is not None:
            change(tree)
        cwd = tree / "rust" if gate[0] == "cargo" else tree
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        done = subprocess.run(
            gate, cwd=cwd, env=env, capture_output=True, text=True, check=False
        )
    # Lean wraps long messages; compare with runs of whitespace collapsed.
    output = re.sub(r"\s+", " ", done.stdout + done.stderr)
    if change is None:
        return None if done.returncode == 0 else f"fails on the unchanged tree:\n{output[-2000:]}"
    if done.returncode == 0:
        return "the gate passed"
    if expected not in output:
        return f"failed without {expected!r}:\n{output[-2000:]}"
    return None


def main() -> int:
    lanes = {"hygiene", "lean", "rust"}
    if len(sys.argv) > 2 or not set(sys.argv[1:]) <= lanes:
        print(__doc__, file=sys.stderr)
        return 2
    wanted = set(sys.argv[1:]) or lanes
    if "lean" in wanted:
        subprocess.run([*BUILD], cwd=ROOT, check=True, capture_output=True)
        subprocess.run([*AUDIT], cwd=ROOT, check=True, capture_output=True)
    cases = [c for c in CASES if c[0] in wanted]
    gates = {(c[0], tuple(c[2])) for c in cases}
    cases += [(lane, "unchanged tree", list(gate), None, "") for lane, gate in sorted(gates)]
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
