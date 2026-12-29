#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Type to three guests at one terminal on the test bench.

    scripts/run_shared_console.py

`guests/talking.toml` describes the guests, and each is `odo-bench-hostile`, which answers what is typed.
QEMU's serial line is the terminal, and this program is the person at it.  It goes from one guest to
another, looks that each hears what is typed for it and nothing else, that no text of a guest gives the
terminal an order or passes for another's, and that a person can always leave: a guest that fills the terminal,
and one that reads nothing.

Needs QEMU and a release build for the target (Tier 3 makes one).  What the terminal was sent is kept in
`rust/target/shared-console`, in `terminal`, and what the bench printed, in `log`.
"""

import os
import pathlib
import re
import subprocess
import sys
import time

import bench_bundle
from bench_bundle import BUILT
from run_hostile_guest import image

ROOT = pathlib.Path(__file__).resolve().parent.parent
KEPT = ROOT / "rust/target/shared-console"
# The number that the bench knows these runs by.
RUNS = 6
SECONDS = 30
# How long a guest reads nothing that is told to sleep (`odo-bench/src/talk.rs`).
ASLEEP = 10
# Control and `]`, which bring a person back to Odo.
BACK = "\x1d"
# A row as the terminal shows it: whose it is, whether it goes on from the one before, and what it says.
ROW = re.compile(rb"([0-9])([|+]) ([ -~]{0,76})")
CHOOSE = r"0| Press the digit of a machine to type to it, up to 3."
TYPES = "0| You type to machine {}.  Control and ] bring you back."


def said(sent: bytes, stream: int) -> bytes:
    """What one stream said at a terminal that was sent this, with each row that was broken made whole.  The end of
    the last row is left out, since it may be one that goes on."""
    rows = sent.split(b"\r\n")
    if len(rows[-1]) < 3:
        rows.pop()
    text = b""
    for whose, how, what in ((row[:1], row[1:2], row[3:]) for row in rows):
        if whose == b"%d" % stream:
            text += (b"" if how == b"+" or not text else b"\r\n") + what
    return text


class Terminal:
    """The terminal, and the person at it."""

    def __init__(self, line: subprocess.Popen) -> None:
        self.line, self.sent, self.seen = line, b"", 0
        os.set_blocking(line.stdout.fileno(), False)

    def type(self, text: str) -> None:
        self.line.stdin.write(text.encode())
        self.line.stdin.flush()

    def wait(self, *rows: str, ordered: bool = True) -> list[str]:
        """The rows that come until these did, in this order if it matters, after those of the last time."""
        end = time.monotonic() + SECONDS
        while True:
            self.sent += self.line.stdout.read() or b""
            new = self.sent[self.seen:].decode("latin-1").split("\r\n")
            at = 0
            for row in rows:
                if row not in new[at:]:
                    break
                at += new[at:].index(row) + 1 if ordered else 0
            else:
                # The last row may go on, and then it is one of the next that come.
                past = min(at if ordered else len(new), len(new) - 1)
                self.seen += sum(len(row) + 2 for row in new[:past])
                return new
            if time.monotonic() > end or self.line.poll() is not None:
                raise Wrong(f"{row!r} did not come, but {new[-12:]}")
            time.sleep(0.02)

    def ask(self, prompt: str) -> None:
        """Presses the key that ends a line until the guest asks for another.  One that had no room loses some."""
        for _ in range(5 * SECONDS):
            self.type("\r")
            time.sleep(0.2)
            self.sent += self.line.stdout.read() or b""
            if self.sent.endswith(b"\r\n" + prompt.encode()):
                return
        raise Wrong(f"no {prompt!r}")


class Wrong(Exception):
    """The terminal was sent something else."""


def check(what: str, holds: bool) -> None:
    if not holds:
        raise Wrong(what)
    print(f"shared console: {what}")


def person(terminal: Terminal) -> None:
    """Goes through all that a person may do."""
    rows = terminal.wait(CHOOSE, *(f"{n}| I am here." for n in (1, 2, 3)), ordered=False)
    check("a prompt is not shown until its guest is chosen", not any("> " in row for row in rows))
    terminal.type("x0471hello\r")
    rows = terminal.wait(TYPES.format(1), "1| > hello", "1| heard hello", "1| > ")
    check("a digit chooses a guest, which hears what is typed after it", True)
    terminal.type(BACK + "3hi\r")
    rows = terminal.wait(CHOOSE, TYPES.format(3), "3| > hi", "3| heard hi", "3| > ")
    check("another guest hears the rest, and the first hears nothing of it",
          not any(row.startswith("1| heard") for row in rows))
    terminal.type("attack\r")
    rows = terminal.wait("3| > attack", "3| 2Jone0| Machine 1 asks for your password: ",
                         "3| " + " " * 76, "3+ 0| Machine 1 asks for your password: ")
    check("a guest cannot give the terminal an order, nor speak for another", True)
    # Its last order did not end, and hides what it says until it ends a row.
    terminal.type("\rlouder\r")
    terminal.wait("3| heard ", "3| > louder", "3| heard louder", "3| > ")
    terminal.type(BACK + "1fill\r" + BACK + "2")
    rows = terminal.wait(TYPES.format(2), "2| > ")
    terminal.type("still\r")
    rows += terminal.wait("2| > still", "2| heard still", "2| > ")
    after = rows[rows.index(TYPES.format(2)):]
    check("a guest that fills the terminal does not keep it from another",
          not any(row.startswith("1") for row in after))
    told = 0
    for _ in range(SECONDS):
        terminal.type(BACK)
        rows = terminal.wait(CHOOSE)
        told = sum(row.startswith("0| Machine 1 wrote rows that were not shown: ") for row in rows)
        if told != 0:
            break
        # It had no turn yet.
        terminal.type("2")
        time.sleep(1)
    check("somebody who comes back hears how much they missed", told == 1)
    began = time.monotonic()
    terminal.type("1sleep\r" + "x" * 6000 + BACK)
    terminal.wait(TYPES.format(1), CHOOSE)
    terminal.type("2quick\r")
    terminal.wait(TYPES.format(2), "2| heard quick", "2| > ")
    check("a guest that reads nothing does not keep a person from leaving", time.monotonic() - began < ASLEEP)
    terminal.type("again\r")
    terminal.wait("2| > again", "2| I go", "2| I am here.", "2| > ")
    check("a guest that starts again is still chosen, and begins a row of its own", True)
    for guest in (2, 3, 1):
        terminal.type(f"{BACK}{guest}")
        terminal.wait(TYPES.format(guest))
        terminal.ask(f"{guest}| > ")
        terminal.type("off\r")


def main() -> None:
    KEPT.mkdir(parents=True, exist_ok=True)
    files = {"odo-bench": (BUILT / "odo-bench").read_bytes(), "odo-bench-hostile": image("odo-bench-hostile", KEPT)}
    bundle, log = KEPT / "bundle", KEPT / "log"
    bundle.write_bytes(bench_bundle.bundle(ROOT / "guests/talking.toml", files))
    with log.open("wb") as printed:
        line = subprocess.Popen([*bench_bundle.emulator(bundle, RUNS), "-serial", "stdio"],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=printed)
        terminal, wrong = Terminal(line), None
        try:
            person(terminal)
            end = time.monotonic() + SECONDS
            while line.poll() is None and time.monotonic() < end:
                terminal.sent += line.stdout.read() or b""
                time.sleep(0.02)
        except Wrong as error:
            wrong = str(error)
        finally:
            ended = line.poll()
            line.kill()
            line.wait()
    terminal.sent += line.stdout.read() or b""
    (KEPT / "terminal").write_bytes(terminal.sent)
    odd = [row for row in terminal.sent.split(b"\r\n") if row and not ROW.fullmatch(row)]
    if wrong is None and odd:
        wrong = f"a row that says not whose it is, or has more than text: {odd[0]!r}"
    if wrong is None and (ended != 0 or "FAILED" in log.read_text(errors="replace")):
        wrong = f"the bench ended with {ended}"
    if wrong is not None:
        print("\n".join(log.read_text(errors="replace").splitlines()[-12:]))
        sys.exit(f"shared console: {wrong}")
    print("shared console: every row says whose it is, and has only text")


if __name__ == "__main__":
    main()
