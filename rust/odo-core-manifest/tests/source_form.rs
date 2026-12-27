// SPDX-License-Identifier: MIT
//! The validator reads what `scripts/make_manifest.py` writes.

use std::path::PathBuf;
use std::process::Command;
use std::{fs, io};

use odo_core_manifest::{Manifest, Refusal, Table};
use odo_core_sha256::digest;

/// Compiles the example with one line replaced, or gives nothing if the tool
/// refuses it.
fn compile(name: &str, change: Option<(&str, &str)>) -> io::Result<Option<Vec<u8>>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let place = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    fs::create_dir_all(&place)?;
    for image in [
        "clock.elf",
        "monitor.elf",
        "console.elf",
        "disk.elf",
        "Image",
        "screen.elf",
        "input.elf",
    ] {
        fs::write(place.join(image), image)?;
    }
    let mut source = fs::read_to_string(root.join("examples/two_guests.toml"))?;
    if let Some((old, new)) = change {
        assert_eq!(source.matches(old).count(), 1, "{old}");
        source = source.replace(old, new);
    }
    let [input, output] = ["source.toml", "manifest"].map(|file| place.join(file));
    fs::write(&input, source)?;
    let done = Command::new("python3")
        .arg(root.join("scripts/make_manifest.py"))
        .args([&input, &output, &place])
        .status()?;
    if done.success() {
        fs::read(output).map(Some)
    } else {
        Ok(None)
    }
}

#[test]
fn the_example_is_accepted_and_says_what_its_source_does() {
    let bytes = compile("example", None).unwrap().unwrap();
    let manifest = Manifest::new(&bytes).unwrap();
    // Machine 1 is blue: monitored by program 4, started from image 4, debugged.
    assert_eq!(manifest.rows(Table::Machines), 2);
    assert_eq!(manifest.row(Table::Machines, 1), Some([4, 4, 1]));
    assert_eq!(manifest.row::<3>(Table::Machines, 2), None);
    assert_eq!(manifest.row::<4>(Table::Machines, 1), None);
    // Red may tell itself and the console.
    assert_eq!(manifest.row(Table::Domains, 2), Some([1, 0b10100]));
    // The pool is region 2, and the disk service, program 3, may write it.
    assert_eq!(manifest.row(Table::Shares, 2), Some([2, 3, 1]));
    // Program 5 draws, program 6 hears.  Blue's pictures are in region 5, which the
    // screen's program may read.
    assert_eq!(manifest.row(Table::Desktops, 0), Some([5, 6]));
    let name = u64::from_le_bytes(*b"blue\0\0\0\0");
    assert_eq!(
        manifest.row(Table::Windows, 1),
        Some([1, 5, name, 0, 0x20_40cc, 1280, 720, 2, 1])
    );
    assert_eq!(manifest.row(Table::Shares, 4), Some([5, 5, 0]));
    // The hash is the one the core gives the image's bytes.
    let [item, hash @ ..] = manifest.row::<5>(Table::Images, 0).unwrap();
    assert_eq!((item, Some(hash)), (1, digest(b"clock.elf")));
}

#[test]
fn a_system_that_breaks_a_rule_compiles_and_is_refused() {
    for (name, change, refusal) in [
        (
            "unsaid",
            (
                "confidential = true\nreaches = [\"console\"]",
                "confidential = true",
            ),
            Refusal::UndeclaredFlow,
        ),
        (
            "leak",
            ("writers = [\"red-disk\"]", "writers = [\"blue-monitor\"]"),
            Refusal::ShareAgainstFlow,
        ),
        (
            "greedy",
            ("budget = 162000", "budget = 540000"),
            Refusal::Overcommitted,
        ),
        (
            "twins",
            (
                "name = \"blue\", color = 0x2040cc",
                "name = \"red\", color = 0xcc2020",
            ),
            Refusal::WindowsAlike,
        ),
        (
            "eavesdropper",
            ("input = \"input\"\n", "input = \"screen\"\n"),
            Refusal::OneService,
        ),
    ] {
        let bytes = compile(name, Some(change)).unwrap().unwrap();
        assert_eq!(Manifest::new(&bytes).unwrap_err(), refusal, "{name}");
    }
}

#[test]
fn a_source_with_a_mistake_is_not_compiled() {
    for (name, change) in [
        ("key", ("debugged = true", "debuged = true")),
        ("type", ("debugged = true", "debugged = 1")),
        ("name", ("owner = \"clock\"", "owner = \"clocks\"")),
        ("window", ("pictures = \"blue\"\n", "")),
        ("missing", ("file = \"Image\"", "file = \"image\"")),
    ] {
        assert_eq!(compile(name, Some(change)).unwrap(), None, "{name}");
    }
}
