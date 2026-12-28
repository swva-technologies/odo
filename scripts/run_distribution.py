#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Boot a distribution from its own disk under Odo's monitor on the test bench.

    scripts/run_distribution.py          # each of them, up to its login prompt
    scripts/run_distribution.py ubuntu   # this one
    scripts/run_distribution.py pins     # only checks that each pin has its form

`guests/distributions.json` pins the image that a distribution publishes for its disk, and
`guests/NAME.toml` describes the machine.  Nothing in the image is changed before the machine
starts, and Odo knows nothing of what is in it.  The bench loads lean-boot, the guest's firmware
(decision D24), as it loads a kernel.  lean-boot finds the boot loader on the disk, that finds the
kernel, and so on.  This program reads what they print, ends the machine at the login prompt, and
looks whether the machine wrote to its disk.

Needs QEMU and its `qemu-img`, a release build for the target, and the firmware that
`scripts/check_guest_firmware.py build` leaves (Tier 3 makes both).  The images are kept under
rust/target/distributions, and so is what each printed the last time, in `NAME.log`.
"""

import json
import pathlib
import re
import subprocess
import sys
import tempfile
import time

import bench_bundle
import check_guest_firmware
from pinned_file import digest, fetched

ROOT = pathlib.Path(__file__).resolve().parent.parent
PINS = ROOT / "guests/distributions.json"
KEPT = ROOT / "rust/target/distributions"
SHAPES = {
    "image": r"https://(cloud-images\.ubuntu\.com|cloud\.debian\.org|dl\.fedoraproject\.org)"
             "/[A-Za-z0-9/._+-]+",
    "sha256": "[0-9a-f]{64}",
}
# What the bench knows this work by.
WORK = 3
# What must be printed, in this order.  The last is the prompt, whose line does not end.
STAGES = {
    "the firmware starts": rb"^lean-boot \d",
    "it starts the disk's boot loader": rb"\\EFI\\BOOT\\BOOTAA64\.EFI starts",
    "the kernel finds the firmware": rb"efi: EFI v[\d.]+ by lean-boot",
    "the kernel has both processors": rb"smp: Brought up 1 node, 2 CPUs",
    "the kernel mounts the disk": rb"\(vda\d+\): mounted filesystem|"
                                  rb"\(device vda\d+\): first mount of filesystem",
    "a login prompt": rb"^\w+ login: ",
}
SECONDS = 300


def pinned() -> dict[str, dict[str, str]]:
    """The pins, if each has every field in its one form and no other field."""
    pins = json.loads(PINS.read_text())
    wrong = [f"{name}.{field}" for name, pin in pins.items() for field in SHAPES.keys() | pin.keys()
             if not re.fullmatch(SHAPES.get(field, "(?!)"), str(pin.get(field)))]
    if wrong:
        sys.exit(f"distribution: {PINS.name}: wrong {', '.join(sorted(wrong))}")
    return pins


def firmware() -> bytes:
    """The guest firmware's image, if it is the pinned one."""
    pin = check_guest_firmware.pinned()
    image = check_guest_firmware.KEPT / pin["image"]
    if not image.exists() or digest(image) != pin["sha256"]:
        sys.exit("distribution: no firmware (scripts/check_guest_firmware.py build)")
    return image.read_bytes()


def reached(printed: bytes) -> list[str]:
    """The stages that these lines show, up to the first that they do not."""
    done, at = [], 0
    for stage, shape in STAGES.items():
        found = re.compile(shape, re.MULTILINE).search(printed, at)
        if found is None:
            break
        done.append(stage)
        at = found.end()
    return done


def boot(name: str, pin: dict[str, str]) -> None:
    image = fetched(KEPT / f"{name}.img", pin["image"], pin["sha256"], f"distribution, {name}")
    built = bench_bundle.BUILT / "odo-bench"
    bundle, log = KEPT / f"{name}.bundle", KEPT / f"{name}.log"
    bundle.write_bytes(bench_bundle.bundle(
        ROOT / f"guests/{name}.toml", {"odo-bench": built.read_bytes(), "lean-boot.img": firmware()}))
    with tempfile.TemporaryDirectory(dir=KEPT) as room, log.open("wb") as printed:
        # The bench opens the file `disk` where it runs.
        disk = pathlib.Path(room) / "disk"
        subprocess.run(["qemu-img", "convert", "-O", "raw", str(image), str(disk)], check=True)
        machine = subprocess.Popen(bench_bundle.emulator(bundle, WORK), cwd=room,
                                   stdin=subprocess.DEVNULL, stdout=printed,
                                   stderr=subprocess.STDOUT)
        end = time.monotonic() + SECONDS
        while machine.poll() is None and time.monotonic() < end:
            time.sleep(0.5)
            if len(reached(log.read_bytes())) == len(STAGES):
                break
        ended = machine.poll()
        machine.kill()
        machine.wait()
        # It says 1 if they differ.
        same = subprocess.run(["qemu-img", "compare", "-q", str(image), str(disk)],
                              check=False).returncode
    done = reached(log.read_bytes())
    missing = [stage for stage in STAGES if stage not in done]
    if missing:
        print(b"\n".join(log.read_bytes().splitlines()[-60:]).decode(errors="replace"))
        how = f"took over {SECONDS} seconds" if ended is None else f"ended with {ended}"
        sys.exit(f"distribution, {name}: the bench {how} before this: {missing[0]}")
    if same != 1:
        sys.exit(f"distribution, {name}: what the machine wrote is not on its disk")
    print(f"distribution, {name}: {', '.join(done)}; and it wrote to its disk")


def main() -> int:
    pins = pinned()
    if sys.argv[1:] == ["pins"]:
        return 0
    wanted = sys.argv[1:] or list(pins)
    if len(sys.argv) > 2 or not set(wanted) <= pins.keys():
        print(__doc__, file=sys.stderr)
        return 2
    for name in wanted:
        boot(name, pins[name])
    return 0


if __name__ == "__main__":
    sys.exit(main())
