#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check or bump Odo's version across every site that states it.

    scripts/version_sync.py check          # every site equals lakefile.toml
    scripts/version_sync.py bump 0.1.1     # rewrite every site, write the
                                           # changelog entry's heading, check

`lakefile.toml` is the canonical source.  Each site is one file and one
pattern whose single capture group is the version; a site whose pattern
matches nothing, or more than once, is a failure (fail closed).  To add a
site, add one row to SITES.  `rust/Cargo.lock` is not listed: the Rust gates
run cargo with `--locked`, so Cargo itself refuses a lock file that disagrees
with `rust/Cargo.toml`, and `bump` refreshes it through cargo.
"""

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
VERSION = r"([0-9]+\.[0-9]+\.[0-9]+)"

# (path, pattern) — the canonical site first.
SITES = [
    ("lakefile.toml", rf'^version = "{VERSION}"$'),
    ("rust/Cargo.toml", rf'^\[workspace\.package\][^\[]*?^version = "{VERSION}"$'),
    ("CLAUDE.md", rf"Lake build system, version {VERSION}\b"),
    ("README.md", rf"badge/version-{VERSION}-"),
    ("README.md", rf"^\| Version \| `{VERSION}` \|$"),
    ("docs/spec/ODO_SPEC.md", rf"^\*\*Version:\*\* `{VERSION}`$"),
]


def matches(path: str, pattern: str):
    text = (ROOT / path).read_text()
    return text, list(re.finditer(pattern, text, re.MULTILINE | re.DOTALL))


def check() -> int:
    canonical = None
    errors = []
    for path, pattern in SITES:
        _, found = matches(path, pattern)
        if len(found) != 1:
            errors.append(f"{path}: pattern {pattern!r} matched {len(found)} times, expected 1")
            continue
        version = found[0].group(1)
        canonical = canonical or version
        if version != canonical:
            errors.append(f"{path}: {version} != lakefile.toml {canonical}")
    if errors:
        print("version sync FAILED:", *errors, sep="\n  ", file=sys.stderr)
        return 1
    print(f"version sync: {len(SITES)} sites at {canonical}")
    return 0


def bump(new: str) -> int:
    if not re.fullmatch(VERSION, new):
        print(f"not a version: {new}", file=sys.stderr)
        return 1
    for path, pattern in SITES:
        text, found = matches(path, pattern)
        if len(found) != 1:
            print(f"{path}: pattern matched {len(found)} times", file=sys.stderr)
            return 1
        m = found[0]
        text = text[: m.start(1)] + new + text[m.end(1) :]
        (ROOT / path).write_text(text)
    subprocess.run(["cargo", "update", "--workspace", "--offline"], cwd=ROOT / "rust", check=True)
    subprocess.run([sys.executable, str(ROOT / "scripts/changelog_entries.py"), "--stub", new], check=True)
    print(f"bumped to {new}; replace <summary> in docs/changelog/entries/v{new}.md")
    return check()


if __name__ == "__main__":
    if sys.argv[1:2] == ["check"] and len(sys.argv) == 2:
        sys.exit(check())
    if sys.argv[1:2] == ["bump"] and len(sys.argv) == 3:
        sys.exit(bump(sys.argv[2]))
    print(__doc__, file=sys.stderr)
    sys.exit(2)
