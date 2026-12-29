#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write the boot bundle that the test bench starts its guests from.

    scripts/bench_bundle.py SOURCE OUTPUT FILES

SOURCE describes a system, as `scripts/make_manifest.py` reads it, and two things more: `runs`,
which says for each run what to add to each machine, and `line`, which every kernel's command line
begins with.  A run's own `line` is the rest of it, and a machine that is given none has no command
line.  Each whole line is an image of the bundle.  The bench does the runs in their order, each from
a manifest of its own.  FILES is the directory that the images' files are in.
"""

import copy
import pathlib
import sys
import tomllib

import make_bundle
import make_manifest

# Where `odo-bench` looks for the bundle, and for the number that says which of its runs these are.
BUNDLE, WANTED = 0x48000000, 0x47FFF000
# When the machine starts, which is 1,800,000,000 seconds after 1970 began.  The guests look at it.
NOW = "2027-01-15T08:00:00"
# Where a release build for the target leaves its programs.
BUILT = (pathlib.Path(__file__).resolve().parent.parent
         / "rust/target/aarch64-unknown-none-softfloat/release")


def bundle(source: pathlib.Path, files: dict[str, bytes]) -> bytes:
    """The bundle: the images of the source in their order, the runs' lines, and the manifests."""
    return make_bundle.bundle(items(source, files))


def items(source: pathlib.Path, files: dict[str, bytes],
          more: dict[str, str] | None = None) -> list[tuple[str, bytes]]:
    """What is in the bundle: a kind and a content each.  `more` has command lines for machines that no
    run gives one."""
    with source.open("rb") as file:
        system = tomllib.load(file)
    start, runs = system.pop("line", ""), system.pop("runs")
    named = sorted(system["images"].values(), key=lambda image: image["item"])
    if [image["item"] for image in named] != list(range(len(named))):
        raise make_manifest.Mistake("the images are not the bundle's first items")
    contents = [files[image["file"]] for image in named]
    manifests = []
    given = {machine: {"line": line} for machine, line in (more or {}).items()}
    for run in runs:
        described, lines = copy.deepcopy(system), {}
        for machine, added in (given | run).items():
            if "line" not in added:
                described["machines"][machine] |= added
                continue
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
    return [*zip(kinds, contents), *(("manifest", m) for m in manifests)]


def emulator(path: pathlib.Path, wanted: int) -> list[str]:
    """The command that has QEMU run the bench, with a bundle where it looks for one and the number
    that says which runs these are."""
    return ["qemu-system-aarch64", "-machine", "virt,virtualization=on,gic-version=2",
            "-cpu", "cortex-a76", "-smp", "4", "-m", "768M", "-nodefaults",
            "-nographic", "-semihosting-config", "enable=on,target=native", "-rtc", f"base={NOW}",
            "-kernel", str(BUILT / "odo-bench"),
            "-device", f"loader,file={path},addr={BUNDLE:#x},force-raw=on",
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
