#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check guests' device trees against Linux's own description of them.

    scripts/check_device_tree.py

The proofs say that a tree holds what the specification says it holds.  Whether
that is what a kernel expects is decided by the kernel's bindings, so the trees
that the linked core writes go through the Devicetree project's validator,
`dt-validate`, as rpi5_machine's do.

The validator comes from PyPI, each file held to a hash, and the bindings from
one commit of Linux.  Both are kept under rust/target.  They check what was
built and are no part of it.
"""

import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import venv

ROOT = pathlib.Path(__file__).resolve().parent.parent
LINUX = "https://github.com/torvalds/linux.git"
COMMIT = "7d0a66e4bb9081d75c82ec4957c50034cb0ea449"  # v6.18
BINDINGS = "Documentation/devicetree/bindings"
KEPT = ROOT / "rust/target/device-tree"
LISTS = [ROOT / "scripts/device_tree_build_tools.txt", ROOT / "scripts/device_tree_tools.txt"]

# What the bindings may not know: Odo's own board.
BOARD = re.compile(r": /: failed to match any schema with compatible: \['odo,virtual-board'\]$")
# What the bindings do not know, though every kernel that has restricted pools reads it on any
# device (`of_dma_configure_id`): the disk names its pool, the devices of a window theirs, and the
# network device and the firmware's disk their own.  So does the bus that a device with the common pool reaches memory by
# (`of_dma_get_max_cpu_address`, `of_dma_configure_id`).
POOL = re.compile(r": virtio_mmio@a00(0000 \(virtio,mmio\): memory-region: \[\[2|"
                  r"[123]000 \(virtio,mmio\): memory-region: \[\[3|"
                  r"4000 \(virtio,mmio\): memory-region: \[\[4|5000 \(virtio,mmio\): memory-region: \[\[7|"
                  r"6000 \(virtio,mmio\): memory-region: \[\[8|7000 \(virtio,mmio\): memory-region: \[\[9)\]\] is not of type 'object'$|"
                  r": virtio_mmio@a010000 \(virtio,mmio\): memory-region: \[\[10\]\] is not of type 'object'$|"
                  r": virtio_mmio@a00[04567]000 \(virtio,mmio\): (interconnects: \[\[6\]\]|"
                  r"interconnect-names: \['dma-mem'\]) is not of type 'object'$")
# A value no binding allows, of the same length as the one it replaces, and what
# the validator then says.
RIGHT, WRONG = b"hvc\0", b"hvx\0"
REFUSED = re.compile(r"psci.*method.*hvx.*is not one of")


def run(*command, **options) -> str:
    done = subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, text=True,
                          check=False, **options)
    if done.returncode != 0:
        sys.exit(f"{' '.join(str(c) for c in command)} failed")
    return done.stdout


def install(tools: pathlib.Path) -> None:
    """The validator, in an environment of its own."""
    wanted = "".join(path.read_text() for path in LISTS)
    mark = tools / "installed"
    if mark.exists() and mark.read_text() == wanted + sys.version:
        return
    shutil.rmtree(tools, ignore_errors=True)
    venv.create(tools, with_pip=True)
    # One package is built here, by the tools of the first list alone.
    path = {**os.environ, "PATH": f"{tools / 'bin'}:{os.environ['PATH']}"}
    for needed in LISTS:
        run(tools / "bin/pip", "--disable-pip-version-check", "install", "--quiet", "--no-deps",
            "--require-hashes", "--no-build-isolation", "--only-binary", ":all:", "--no-binary",
            "pylibfdt", "-r", needed, env=path)
    mark.write_text(wanted + sys.version)


def prepare(tools: pathlib.Path) -> pathlib.Path:
    """The bindings, in the form the validator reads."""
    schema = KEPT / f"{COMMIT}.json"
    # What is kept was made by one version of the validator.
    if schema.exists() and schema.stat().st_mtime >= (tools / "installed").stat().st_mtime:
        return schema
    with tempfile.TemporaryDirectory(dir=KEPT) as linux:
        def git(*arguments):
            run("git", "-C", linux, *arguments)
        git("init", "--quiet")
        git("remote", "add", "origin", LINUX)
        git("sparse-checkout", "set", BINDINGS)
        git("fetch", "--quiet", "--depth", "1", "--filter=blob:none", "origin", COMMIT)
        git("-c", "advice.detachedHead=false", "checkout", "--quiet", COMMIT)
        made = run(tools / "bin/dt-mk-schema", "-j", f"{linux}/{BINDINGS}")
    new = schema.with_suffix(".new")
    new.write_text(made)
    new.replace(schema)
    return schema


def messages(tools: pathlib.Path, schema: pathlib.Path, tree: pathlib.Path) -> list[str]:
    """What the validator says of a tree, with every unknown name reported."""
    said = run(tools / "bin/dt-validate", "-m", "-s", schema, tree, stderr=subprocess.STDOUT)
    return [line for line in said.splitlines()
            if line.strip() and not line.startswith("\tfrom schema")]


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    KEPT.mkdir(parents=True, exist_ok=True)
    tools = KEPT / "tools"
    install(tools)
    schema = prepare(tools)
    failures = 0
    with tempfile.TemporaryDirectory() as directory:
        run("cargo", "test", "--quiet", "--locked", "-p", "odo-core-device-tree", "--test",
            "written_trees", "--", "--ignored", cwd=ROOT / "rust",
            env={**os.environ, "ODO_DEVICE_TREES": directory})
        trees = sorted(pathlib.Path(directory).glob("*.dtb"))
        if not trees:
            sys.exit("no tree was written")
        for tree in trees:
            said = messages(tools, schema, tree)
            # The validator read the tree only if it met the board's name.
            boards = [line for line in said if BOARD.search(line)]
            if len(boards) != 1 or not all(BOARD.search(line) or POOL.search(line) for line in said):
                failures += 1
                print(f"{tree.name}:", *(said or ["the validator said nothing"]), sep="\n  ")
        contents = trees[0].read_bytes()
        if contents.count(RIGHT) != 1:
            sys.exit("the tree has no power call method to spoil")
        spoiled = pathlib.Path(directory) / "spoiled.dtb"
        spoiled.write_bytes(contents.replace(RIGHT, WRONG))
        if not any(REFUSED.search(line) for line in messages(tools, schema, spoiled)):
            failures += 1
            print("the validator accepts a power call method that does not exist")
    if failures:
        return 1
    print(f"device trees: {len(trees)} agree with Linux's bindings")
    return 0


if __name__ == "__main__":
    sys.exit(main())
