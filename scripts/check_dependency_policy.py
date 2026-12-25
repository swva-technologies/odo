#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Hold every dependency to what the project allows it to be.

    scripts/check_dependency_policy.py                    # judge the tree
    scripts/check_dependency_policy.py --metadata FILE    # judge FILE, a saved
                                                          # `cargo metadata`

Odo links no third-party code.  This gate asks Cargo itself
(`cargo metadata`, the real tool, not a TOML scan) for the fully resolved
dependency graph of every target and platform, and fails unless every package is either

* an in-tree workspace crate (no `source`), or
* one of seLe4n's userspace crates, fetched from the seLe4n repository at
  an exact commit.

A package it cannot classify is refused (fail closed).

It also keeps `odo-untrusted`, whose `open` takes the content out of an
`Untrusted` value, to the crates allowed to call it: `odo-types`, which
re-exports the type alone, and the Rust face of each proved core.  A new
core's face is added to OPENERS.

The Lean side gets the same treatment from `lake-manifest.json` (Lake's own
resolved lock file, read as JSON): seLe4n must be the only Lake package, and
it must be pinned to the same commit as the Rust crates, so the Rust and Lean
views of the kernel are always one kernel.
"""

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUST_DIR = ROOT / "rust"
LAKE_MANIFEST = ROOT / "lake-manifest.json"
SELE4N_URL = "https://github.com/hatter6822/seLe4n"
SELE4N_SOURCE = re.compile(
    r"^git\+https://github\.com/hatter6822/seLe4n\?rev=([0-9a-f]{40})#([0-9a-f]{40})$"
)
SELE4N_CRATES = {"sele4n-types", "sele4n-abi", "sele4n-sys"}
OPENERS = {
    "odo-types", "odo-core-decode", "odo-core-distributor", "odo-core-exception",
    "odo-core-memory-map", "odo-core-message", "odo-core-power", "odo-core-system-register",
    "odo-core-timer",
}


def cargo_metadata() -> str:
    return subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--locked"],
        cwd=RUST_DIR,
        check=True,
        capture_output=True,
        text=True,
    ).stdout


def main() -> int:
    if sys.argv[1:] and (len(sys.argv) != 3 or sys.argv[1] != "--metadata"):
        print(__doc__, file=sys.stderr)
        return 2
    meta = json.loads(pathlib.Path(sys.argv[2]).read_text() if sys.argv[1:] else cargo_metadata())
    members = set(meta["workspace_members"])
    revs = set()
    errors = []
    packages = meta["packages"]
    if not packages:
        errors.append("cargo metadata resolved no packages")
    for pkg in packages:
        name, source = pkg["name"], pkg["source"]
        if source is None:
            if name not in OPENERS and any(
                d["name"] == "odo-untrusted" for d in pkg["dependencies"]
            ):
                errors.append(f"{name}: depends on odo-untrusted, which only a core's face may open")
            if pkg["id"] not in members:
                errors.append(f"{name}: path dependency outside the workspace")
            continue
        m = SELE4N_SOURCE.match(source)
        if m is None or name not in SELE4N_CRATES:
            errors.append(f"{name}: third-party dependency from {source}")
            continue
        if m.group(1) != m.group(2):
            errors.append(f"{name}: not pinned to an exact commit ({source})")
        revs.add(m.group(2))
    lake = json.loads(LAKE_MANIFEST.read_text())
    lake_pkgs = lake.get("packages", [])
    for pkg in lake_pkgs:
        if pkg.get("name") != "seLe4n" or pkg.get("type") != "git" or pkg.get("url") != SELE4N_URL:
            errors.append(f"Lake package {pkg.get('name')!r}: not the seLe4n repository")
            continue
        if not re.fullmatch(r"[0-9a-f]{40}", pkg.get("inputRev") or "") or pkg.get(
            "inputRev"
        ) != pkg.get("rev"):
            errors.append("Lake seLe4n: `rev` in lakefile.toml is not an exact commit")
        revs.add(pkg.get("rev"))
    if not any(p.get("name") == "seLe4n" for p in lake_pkgs):
        errors.append("lake-manifest.json resolves no seLe4n package")
    if len(revs) != 1:
        errors.append(f"seLe4n pinned to {len(revs)} commits across Cargo and Lake: {sorted(revs)}")
    if errors:
        print("dependency policy violated:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1
    print(
        f"dependency policy: {len(packages)} Cargo and {len(lake_pkgs)} Lake packages, "
        f"none third-party; seLe4n pinned at {next(iter(revs))}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
