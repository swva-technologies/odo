#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write the boot bundle that the test bench starts its guests from.

    scripts/bench_bundle.py SOURCE OUTPUT FILES

SOURCE describes a system, as `scripts/make_manifest.py` reads it, and two things more: `runs`,
which says for each run what to add to each machine, and `line`, which every kernel's command line
begins with.  A run's own `line` is the rest of it.  Each whole line is an image of the bundle.  The bench does the runs in their order, each from a
manifest of its own.  FILES is the directory that the images' files are in.
"""

import copy
import pathlib
import sys
import tomllib

import make_bundle
import make_manifest

# Where `odo-bench` looks for the bundle, and for the number that says which of its runs these are.
BUNDLE, WANTED = 0x48000000, 0x47FFF000


def bundle(source: pathlib.Path, files: dict[str, bytes]) -> bytes:
    """The bundle: the images of the source in their order, the runs' lines, and the manifests."""
    with source.open("rb") as file:
        system = tomllib.load(file)
    start, runs = system.pop("line", ""), system.pop("runs")
    named = sorted(system["images"].values(), key=lambda image: image["item"])
    if [image["item"] for image in named] != list(range(len(named))):
        raise make_manifest.Mistake("the images are not the bundle's first items")
    contents = [files[image["file"]] for image in named]
    manifests = []
    for run in runs:
        described, lines = copy.deepcopy(system), {}
        for machine, added in run.items():
            image = f"{machine} line"
            lines[image] = (start + added["line"]).encode()
            described["images"][image] = {"item": len(contents), "file": image}
            contents.append(lines[image])
            others = {key: value for key, value in added.items() if key != "line"}
            described["machines"][machine] |= others | {"command_line": image}
        manifests.append(make_manifest.manifest(described, (files | lines).__getitem__))
    programs = {image["image"] for image in system["programs"].values()}
    kinds = ["component" if image in programs else "guest" for image in
             sorted(system["images"], key=lambda name: system["images"][name]["item"])]
    kinds += ["guest"] * (len(contents) - len(kinds))
    return make_bundle.bundle([*zip(kinds, contents), *(("manifest", m) for m in manifests)])


def loaded(path: pathlib.Path, wanted: int) -> list[str]:
    """What has QEMU put a bundle where the bench looks, and say which runs these are."""
    return ["-device", f"loader,file={path},addr={BUNDLE:#x},force-raw=on",
            "-device", f"loader,data={wanted},data-len=8,addr={WANTED:#x}"]


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    source, output, directory = map(pathlib.Path, sys.argv[1:])
    with source.open("rb") as file:
        names = {image["file"] for image in tomllib.load(file)["images"].values()}
    files = {name: (directory / name).read_bytes() for name in names}
    output.write_bytes(bundle(source, files))
    return 0


if __name__ == "__main__":
    sys.exit(main())
