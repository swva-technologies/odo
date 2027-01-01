#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Hold every dependency to what the project allows it to be.

    scripts/check_dependency_policy.py                    # judge the tree
    scripts/check_dependency_policy.py --metadata FILE    # judge FILE, a saved
                                                          # `cargo metadata`

Odo links no third-party code.  This gate asks Cargo itself
(`cargo metadata`, the real tool, not a TOML scan) for the fully resolved
dependency graph of every target and platform, and fails unless every package is either

* an in-tree workspace crate (no `source`),
* one of seLe4n's userspace crates, fetched from the seLe4n repository at
  an exact commit,
* one of Cada's proved allocator cores (decision D19), fetched from the Cada
  repository at CADA_COMMIT,
* Lean-gz's proved gzip decoder (decision D23), fetched from the Lean-gz
  repository at LEAN_GZ_COMMIT, or
* Lean-sha256's proved hash (decision D33), fetched from the Lean-sha256
  repository at LEAN_SHA256_COMMIT.

A package it cannot classify is refused (fail closed).  What each package
declares is held to the same list, because Cargo leaves out of the graph a
dependency of a feature that is off, and one that has no library.

It also keeps `odo-untrusted`, whose `open` takes the content out of an
`Untrusted` value, to the crates allowed to call it: `odo-types`, which
re-exports the type alone, and the Rust face of each proved core.  A new
core's face is added to OPENERS.

The Lean side gets the same treatment from `lake-manifest.json` (Lake's own
resolved lock file, read as JSON): the only Lake packages are seLe4n, Cada,
Lean-gz and Lean-sha256, and all must be there.  Each is required by Odo itself and pinned to
the commit its Rust crates are, so the Rust and Lean views of the kernel are
always one kernel, and the allocator, the decoder and the hash Odo proves things about
are the ones it links.
`tests/ModuleAudit.lean` holds what Odo's modules may import from them.
"""

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUST_DIR = ROOT / "rust"
LAKE_MANIFEST = ROOT / "lake-manifest.json"
# The commit of Cada that was reviewed.  Moving to another one changes this line,
# `lakefile.toml` and `rust/Cargo.toml` together.
CADA_COMMIT = "eb03d5f7f9c1d9a14e85d38bff3c8efe43c15419"
# The commit of Lean-gz that was reviewed, held the same way.
LEAN_GZ_COMMIT = "f588c8be7898c40543ee1b168024a7de2c6e5bbb"
# The commit of Lean-sha256 that was reviewed, held the same way.
LEAN_SHA256_COMMIT = "605911acb1f43183f86d6edebf260d7a529c5f29"
# Lake package name -> (repository, the crates Odo may use, the one commit
# allowed, or None where every use must only agree).
FIRST_PARTY = {
    "seLe4n": ("https://github.com/swva-technologies/seLe4n",
               {"sele4n-types", "sele4n-abi", "sele4n-sys"}, None),
    "Cada": ("https://github.com/swva-technologies/cada",
             {"cada-pool", "cada-tree", "cada-heap"}, CADA_COMMIT),
    "LeanGz": ("https://github.com/swva-technologies/lean-gz", {"lean-gz"}, LEAN_GZ_COMMIT),
    "LeanSha256": ("https://github.com/swva-technologies/lean-sha256", {"lean-sha256"}, LEAN_SHA256_COMMIT),
}
GIT_SOURCE = re.compile(r"git\+([^?#]+)\?rev=([0-9a-f]{40})(?:#([0-9a-f]{40}))?")
# Who may open what a guest chose: the cores' faces, and the test bench, which stands in
# for the kernel and so holds the guest's registers.
OPENERS = {
    "odo-types", "odo-bench", "odo-core-clock", "odo-core-watchdog", "odo-core-console", "odo-core-decode",
    "odo-core-display", "odo-core-distributor", "odo-core-exception", "odo-core-memory-map", "odo-core-message",
    "odo-core-power", "odo-core-socket", "odo-core-switch", "odo-core-system-register", "odo-core-timer",
    "odo-core-virtio-device", "odo-core-virtio-input", "odo-core-virtio-transport", "odo-core-virtqueue", "odo-pool",
}


def cargo_metadata() -> str:
    return subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--locked"],
        cwd=RUST_DIR,
        check=True,
        capture_output=True,
        text=True,
    ).stdout


def owner(name: str, source: str) -> tuple[str, str, str] | None:
    """The project a fetched crate belongs to, the commit asked for and the one
    resolved ("" in a declaration), or None if the crate is not one Odo may use."""
    m = GIT_SOURCE.fullmatch(source)
    for project, (url, crates, _) in FIRST_PARTY.items():
        if m and m.group(1) == url and name in crates:
            return project, m.group(2), m.group(3) or ""
    return None


def main() -> int:
    if sys.argv[1:] and (len(sys.argv) != 3 or sys.argv[1] != "--metadata"):
        print(__doc__, file=sys.stderr)
        return 2
    meta = json.loads(pathlib.Path(sys.argv[2]).read_text() if sys.argv[1:] else cargo_metadata())
    members = set(meta["workspace_members"])
    revs = {project: set() for project in FIRST_PARTY}
    errors = []
    packages = meta["packages"]
    if not packages:
        errors.append("cargo metadata resolved no packages")
    for pkg in packages:
        name, source = pkg["name"], pkg["source"]
        for d in pkg["dependencies"]:
            if d["source"] is None:
                continue
            declared = owner(d["name"], d["source"])
            if declared is None:
                errors.append(f"{name}: declares a third-party dependency, {d['name']}")
            else:
                revs[declared[0]].add(declared[1])
        if source is None:
            if name not in OPENERS and any(
                d["name"] == "odo-untrusted" for d in pkg["dependencies"]
            ):
                errors.append(f"{name}: depends on odo-untrusted, which only a core's face may open")
            if pkg["id"] not in members:
                errors.append(f"{name}: path dependency outside the workspace")
            continue
        found = owner(name, source)
        if found is None:
            errors.append(f"{name}: third-party dependency from {source}")
            continue
        project, asked, resolved = found
        if asked != resolved:
            errors.append(f"{name}: not pinned to an exact commit ({source})")
        revs[project].add(resolved)
    lake = json.loads(LAKE_MANIFEST.read_text())
    lake_pkgs = lake.get("packages", [])
    for pkg in lake_pkgs:
        project = pkg.get("name")
        if (project not in FIRST_PARTY or pkg.get("type") != "git"
                or pkg.get("url") != FIRST_PARTY[project][0]):
            errors.append(f"Lake package {project!r}: third-party, from {pkg.get('url')}")
            continue
        if pkg.get("inherited") is not False:
            errors.append(f"Lake package {project!r}: brought in by another package")
        rev = pkg.get("rev") or ""
        if not re.fullmatch(r"[0-9a-f]{40}", rev) or pkg.get("inputRev") != rev:
            errors.append(f"Lake {project}: `rev` in lakefile.toml is not an exact commit")
        revs[project].add(rev)
    for project, (_, _, commit) in FIRST_PARTY.items():
        if not any(p.get("name") == project for p in lake_pkgs):
            errors.append(f"lake-manifest.json resolves no {project} package")
        if len(revs[project]) > 1:
            errors.append(f"{project} pinned to {len(revs[project])} commits across Cargo "
                          f"and Lake: {sorted(revs[project])}")
        if commit and not revs[project] <= {commit}:
            errors.append(f"{project} is not at the one commit allowed, {commit}: "
                          f"{sorted(revs[project])}")
    if errors:
        print("dependency policy violated:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1
    pins = ", ".join(f"{project} at {rev}" for project in revs for rev in revs[project])
    print(
        f"dependency policy: {len(packages)} Cargo and {len(lake_pkgs)} Lake packages, "
        f"none third-party; {pins}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
