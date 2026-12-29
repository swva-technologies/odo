#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Boot a distribution from its own disk under Odo's monitor on the test bench, and log in.

    scripts/run_distribution.py          # each of them
    scripts/run_distribution.py ubuntu   # this one
    scripts/run_distribution.py pins     # only checks that each pin has its form

`guests/distributions.json` pins the image that a distribution publishes for its disk, and
`guests/NAME.toml` describes the machine.  Odo knows nothing of what is in the image, and nothing in
it is changed before the machine starts, but that one small partition is added.  Such an image has
no user who can log in, and the partition gives its user a password (`scripts/seed_disk.py`).

The bench loads lean-boot, the guest's firmware (decision D24), as it loads a kernel.  lean-boot
finds the boot loader on the disk, that finds the kernel, and so on.  This program reads what they
print.  At the login prompt it types, as somebody at the bench's terminal would who chose this guest: it logs in, asks the
machine for what only its devices can tell, sets a variable of the firmware and restarts the machine.
Then it looks for the variable and switches the machine off.  It starts the bench again, with nothing
kept but the disk's file, and looks once more.

Needs QEMU and its `qemu-img`, a release build for the target, and the firmware that
`scripts/check_guest_firmware.py build` leaves (Tier 3 makes both).  The images are kept under
rust/target/distributions, and so is what each printed the last time, in `NAME.log`, and what was
on its console, in `NAME.console`.
"""

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import tomllib

import bench_bundle
import check_guest_firmware
import seed_disk
from pinned_file import digest, fetched
from run_shared_console import said

ROOT = pathlib.Path(__file__).resolve().parent.parent
PINS = ROOT / "guests/distributions.json"
KEPT = ROOT / "rust/target/distributions"
SHAPES = {
    "image": r"https://(cloud-images\.ubuntu\.com|cloud\.debian\.org|dl\.fedoraproject\.org)"
             "/[A-Za-z0-9/._+-]+",
    "sha256": "[0-9a-f]{64}",
}
# What the bench knows this work by: a machine that is started again once, and one that is not.
TWICE, ONCE = 3, 4
# What the firmware and the kernel must print, in this order.
STAGES = {
    "the firmware starts": rb"^lean-boot \d",
    # The one that any disk may have, or once the distribution made itself a boot option, its own.
    "it starts the disk's boot loader": rb"\\EFI\\\S+\.(EFI|efi) starts",
    "the kernel finds the firmware": rb"efi: EFI v[\d.]+ by lean-boot",
    "the kernel has both processors": rb"smp: Brought up 1 node, 2 CPUs",
    "the kernel mounts the disk": rb"\(vda\d+\): mounted filesystem|"
                                  rb"\(device vda\d+\): first mount of filesystem",
}
# Whoever logs in, as the small partition says it.
USER = "odo"
# A variable that the firmware reads nothing from, and Linux lets anybody change who may.  Its value
# is one that nobody else gives it: seconds to wait.
VARIABLE = "/sys/firmware/efi/efivars/Timeout-8be4df61-93ca-11d2-aa0d-00e098032b8c"
SET = rf"printf '\7\0\0\0\245\132' | sudo tee {VARIABLE} >/dev/null"
GET = f"echo variable: $(sudo od -An -tx1 {VARIABLE} 2>/dev/null)"
LOG_IN = {
    "a login prompt": (rb"^\S+ login: ", USER),
    "it asks for the password": (rb"^Password: ", USER),
}
# What must be on the console, in this order, and what is typed after each.  A line that is typed is
# on the console too, so no answer may look like the command that asks for it.
ASKED = {
    "a shell": (rb"[$] ", "echo size: $(stty size)"),
    "its console has a size": (rb"size: 24 80\r", "echo random: $(cat /sys/class/misc/hw_random/"
                               "rng_current) $(sudo head -c 5000 /dev/hwrng | wc -c)"),
    "random numbers come from their device": (
        rb"random: virtio_rng\.0 5000\r",
        "echo clock: $(cat /sys/class/rtc/rtc0/name) $(date -u +%Y-%m-%d)"),
    "the time comes from its clock": (rb"clock: rtc-pl031 \S+ 2027-01-15\r", GET),
}
# After those: its firmware has another disk, which the kernel does not see.
SETS = {
    "it never had the variable": (rb"variable:\s*\r",
                                  "echo disks: $(ls /sys/class/block | grep -c '^vd.$')"),
    "it sees one disk": (rb"disks: 1\r", f"echo odo > kept; {SET}; {GET}"),
    "it sets the variable": (rb"variable: 07 00 00 00 a5 5a\r", "sudo reboot"),
}
# What is asked of a machine that was started again.
KEEPS = {
    "a shell": (rb"[$] ", GET),
    "it has the variable": (rb"variable: 07 00 00 00 a5 5a\r", "echo file: $(cat kept 2>/dev/null)"),
}
REMEMBERS = {"it has the file on its own disk": (rb"file: odo\r", "sudo poweroff")}
# What it wrote to a system that it only starts from is gone.
FORGETS = {"it starts from the image as it was": (rb"file:\s*\r", "sudo poweroff")}
# Ubuntu's image has no driver for the clock; it is in a package that the image leaves out.
CLOCKLESS = {"ubuntu": {"it answers without a clock's driver": (rb"clock: \d{4}-", GET)}}
# Its machine has no random numbers, and `guests/fedora.toml` says why.
WITHOUT_RANDOM = {"fedora"}
# What a distribution's `cloud-init` finds on the partition: who may log in, that there is no
# network to wait for, and to do nothing else, which takes a minute or two here.
SEED = {
    "meta-data": b"instance-id: odo\n",
    "user-data": f"#cloud-config\nusers:\n  - name: {USER}\n    plain_text_passwd: {USER}\n"
                 "    lock_passwd: false\n    shell: /bin/bash\n"
                 "    sudo: ALL=(ALL) NOPASSWD:ALL\n"
                 "cloud_init_modules: [users_groups]\n"
                 "cloud_config_modules: []\ncloud_final_modules: []\n".encode(),
    "network-config": b"version: 2\nethernets:\n  none:\n    match: {name: none}\n"
                      b"    optional: true\n",
}
# For each time that the machine is started.
SECONDS = 480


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


def talk(machine: subprocess.Popen, asked: dict[str, tuple[bytes, str]], kept: pathlib.Path,
         seconds: int) -> str:
    """Types at the machine's console, and gives what did not appear there, or nothing.  When all did
    it waits for the machine to end."""
    end = time.monotonic() + seconds
    before = kept.read_bytes()
    sent, at, waiting, chosen = b"", 0, list(asked), False
    os.set_blocking(machine.stdout.fileno(), False)
    while time.monotonic() < end:
        ended = machine.poll() is not None
        sent += machine.stdout.read() or b""
        kept.write_bytes(before + sent)
        text = said(sent, 1)
        if sent and not chosen:
            # The digit that chooses the guest, once the terminal says that somebody listens.
            chosen = machine.stdin.write(b"1") == 1
            machine.stdin.flush()
        found = re.compile(asked[waiting[0]][0], re.MULTILINE).search(text, at) if waiting else None
        if found is not None:
            machine.stdin.write(asked[waiting.pop(0)][1].encode() + b"\r")
            machine.stdin.flush()
            at = found.end()
        elif ended:
            break
        else:
            time.sleep(0.2)
    return waiting[0] if waiting else "" if machine.poll() is not None else "it switches itself off"


def beginning(disk: pathlib.Path, size: int) -> str:
    """The hash of the first `size` bytes, which are the image and the small partition."""
    hashed = hashlib.sha256()
    with disk.open("rb") as file:
        while piece := file.read(min(1 << 20, size - file.tell())):
            hashed.update(piece)
    return hashed.hexdigest()


def boot(name: str, pin: dict[str, str]) -> None:
    image = fetched(KEPT / f"{name}.img", pin["image"], pin["sha256"], f"distribution, {name}")
    built = bench_bundle.BUILT / "odo-bench"
    bundle, log = KEPT / f"{name}.bundle", KEPT / f"{name}.log"
    bundle.write_bytes(bench_bundle.bundle(
        ROOT / f"guests/{name}.toml", {"odo-bench": built.read_bytes(), "lean-boot.img": firmware()}))
    asked = dict(ASKED)
    if name in CLOCKLESS:
        asked.popitem()
        asked |= CLOCKLESS[name]
    if name in WITHOUT_RANDOM:
        _, typed = asked.pop("random numbers come from their device")
        asked["its console has a size"] = (asked["its console has a size"][0], typed)
    source = tomllib.loads((ROOT / f"guests/{name}.toml").read_text())
    [sectors] = [disk["sectors"] for disk in source["disks"].values()]
    [part] = source["machines"][name]["disk"]
    fresh = "changes" in part
    again = LOG_IN | KEEPS | (FORGETS if fresh else REMEMBERS)
    kept = {f"after a restart: {what}": how for what, how in again.items()}
    runs = [(TWICE, LOG_IN | asked | SETS | kept),
            (ONCE, {f"after a stop: {what}": how for what, how in again.items()})]
    console = KEPT / f"{name}.console"
    for file in (log, console):
        file.write_bytes(b"")
    with tempfile.TemporaryDirectory(dir=KEPT) as room:
        # The bench opens the file `disk` where it runs.
        disk = pathlib.Path(room) / "disk"
        subprocess.run(["qemu-img", "convert", "-O", "raw", str(image), str(disk)], check=True)
        seed_disk.add(disk, "cidata", SEED)
        size = disk.stat().st_size
        seed_disk.lengthen(disk, sectors)
        system = beginning(disk, size)
        for work, asked in runs:
            run(name, bundle, work, asked, pathlib.Path(room))
        if (beginning(disk, size) == system) != fresh:
            sys.exit(f"distribution, {name}: what the machine wrote is not where it belongs")
    done = [*STAGES, *(what for _, asked in runs for what in asked)]
    print(f"distribution, {name}: {', '.join(done)}, and it switches itself off")


def run(name: str, bundle: pathlib.Path, work: int, asked: dict[str, tuple[bytes, str]],
        room: pathlib.Path) -> None:
    """Starts the bench where the disk is, and holds a machine on it to what it is asked."""
    log, console = KEPT / f"{name}.log", KEPT / f"{name}.console"
    starts = 2 if work == TWICE else 1
    before = log.stat().st_size
    with log.open("ab") as printed:
        # The serial line of QEMU's machine is the other end of the guest's console.
        machine = subprocess.Popen([*bench_bundle.emulator(bundle, work), "-serial", "stdio"],
                                   cwd=room, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=printed)
        try:
            missing = talk(machine, asked, console, starts * SECONDS)
        finally:
            ended = machine.poll()
            machine.kill()
            machine.wait()
    done = reached(log.read_bytes()[before:])
    # What the machine printed on its way comes first.
    missing = next((stage for stage in STAGES if stage not in done), missing)
    if missing or ended != 0:
        for file in (log, console):
            print(b"\n".join(file.read_bytes().splitlines()[-40:]).decode(errors="replace"))
        how = f"took over {starts * SECONDS} seconds" if ended is None else f"ended with {ended}"
        sys.exit(f"distribution, {name}: the bench {how}; missing: {missing or 'nothing'}")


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
