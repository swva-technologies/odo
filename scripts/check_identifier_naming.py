#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Refuse a workstream or phase code in an identifier or a path.

    scripts/check_identifier_naming.py paths    # every file git knows
    scripts/check_identifier_naming.py lean     # every declaration in Odo
    scripts/check_identifier_naming.py rust     # every documented Rust item

Names come from the tools, never from source text: `git ls-files`; the
compiled Lean modules, through `tests/DeclarationNames.lean`; and rustdoc's
output with private items, for the host and for the bare-metal target (each
strips items the other has).  Comments and documentation cannot reach the
check.  Rust locals, and items inside `#[cfg(test)]` or `tests/`, are not in
rustdoc's output and are held to the rule by review.

A code is a word `VM<digits>` or `MM<digits>`, or the words `WS VM` or
`WS MM`, where words break at punctuation and at a lower-to-upper case change:
`vm3_decode`, `Vm3Decode`, `mm4_pool`, `ws_vm_plan` and `parseVM12` are
refused; `VmId`, `vm_id2` and `mmio` are not.
"""

import html.parser
import json
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUST_DIR = ROOT / "rust"
BARE_TARGET = "aarch64-unknown-none-softfloat"
# Documentation is the right place for a plan's codes, file names included.
PROSE_PREFIXES = ("docs/",)
WORD_BREAK = re.compile(r"[^A-Za-z0-9]+|(?<=[a-z0-9])(?=[A-Z])")
# rustdoc's anchors for named parts of an item; headings have no dot.
ITEM_ANCHOR = re.compile(
    r"^(?:method|tymethod|structfield|variant|associatedconstant|associatedtype)\.(.+)$"
)


def is_plan_code(name: str) -> bool:
    words = [w.lower() for w in WORD_BREAK.split(name) if w]
    if any(re.match(r"(?:ws)?(?:vm|mm)[0-9]|ws(?:vm|mm)", w) for w in words):
        return True
    return any(a == "ws" and (b.startswith("vm") or re.fullmatch(r"mm[0-9]*", b)) for a, b in zip(words, words[1:]))


def run(cmd: list[str], cwd: pathlib.Path) -> str:
    done = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
    if done.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed:\n{done.stdout}{done.stderr}")
    return done.stdout


def path_names() -> list[str]:
    listed = run(["git", "ls-files", "-z", "-co", "--exclude-standard"], ROOT).split("\0")
    return [p for p in listed if p and not p.startswith(PROSE_PREFIXES)]


def lean_names() -> list[str]:
    run(["lake", "build", "Odo", "OdoSystem"], ROOT)
    return run(["lake", "env", "lean", "--run", "tests/DeclarationNames.lean"], ROOT).split()


class Anchors(html.parser.HTMLParser):
    """Collects the item names in one rustdoc page's `id` attributes."""

    def __init__(self) -> None:
        super().__init__()
        self.names: list[str] = []

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            m = ITEM_ANCHOR.match(value or "") if key == "id" else None
            if m:
                self.names.append(m.group(1))


def rust_names() -> list[str]:
    meta = json.loads(run(["cargo", "metadata", "--no-deps", "--format-version", "1"], RUST_DIR))
    crates = {
        t["name"].replace("-", "_")
        for p in meta["packages"]
        for t in p["targets"]
        if {"lib", "bin"} & set(t["kind"])
    }
    if not crates:
        sys.exit("cargo metadata listed no crates")
    out = pathlib.Path(meta["target_directory"]) / "naming"
    names = sorted(crates)
    for target in ([], ["--target", BARE_TARGET]):
        # A page left from an earlier run would report an item since renamed.
        docs = out / (target[1] if target else "") / "doc"
        shutil.rmtree(docs, ignore_errors=True)
        cmd = ["cargo", "doc", "--workspace", "--no-deps", "--locked", "--document-private-items"]
        run([*cmd, "--target-dir", str(out), *target], RUST_DIR)
        for crate in sorted(crates):
            pages = list((docs / crate).rglob("*.html"))
            if not pages:
                sys.exit(f"rustdoc wrote no pages for {crate}")
            for page in pages:
                names.append(str(page.relative_to(docs).with_suffix("")))
                anchors = Anchors()
                anchors.feed(page.read_text())
                names.extend(anchors.names)
    return names


SOURCES = {"paths": path_names, "lean": lean_names, "rust": rust_names}


def main() -> int:
    if len(sys.argv) != 2 or sys.argv[1] not in SOURCES:
        print(__doc__, file=sys.stderr)
        return 2
    names = SOURCES[sys.argv[1]]()
    if not names:
        print(f"identifier naming ({sys.argv[1]}): read no names", file=sys.stderr)
        return 1
    bad = sorted({n for n in names if is_plan_code(n)})
    if bad:
        print(f"plan codes in names ({sys.argv[1]}):", *bad, sep="\n  - ", file=sys.stderr)
        return 1
    print(f"identifier naming ({sys.argv[1]}): {len(names)} names, no plan codes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
