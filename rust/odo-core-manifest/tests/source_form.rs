// SPDX-License-Identifier: MIT
//! The validator reads what `scripts/make_manifest.py` writes.

use std::path::PathBuf;
use std::process::Command;
use std::{fs, io};

use lean_sha256::digest;
use odo_core_manifest::{Disk, Image, Manifest, Part, Plan, Refusal, Table};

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
        "initramfs",
        "command_line",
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
    assert_eq!(
        manifest.row(Table::Machines, 1),
        Some([4, 4, 0, 0, 0b1101, 0])
    );
    assert_eq!(manifest.row::<6>(Table::Machines, 2), None);
    assert_eq!(manifest.row::<7>(Table::Machines, 1), None);
    // Red may tell itself and the console.
    assert_eq!(manifest.row(Table::Domains, 2), Some([1, 0b10100]));
    // The disk's pool is region 1, and the disk service, program 3, may write it.
    assert_eq!(manifest.row(Table::Shares, 2), Some([1, 3, 1]));
    // Program 5 draws, program 6 hears.  Blue's pictures are in region 13, which the
    // screen's program may read.
    assert_eq!(manifest.row(Table::Desktops, 0), Some([5, 6]));
    let name = u64::from_le_bytes(*b"blue\0\0\0\0");
    assert_eq!(
        manifest.row(Table::Windows, 1),
        Some([1, 13, name, 0, 0x20_40cc, 1280, 720, 2, 1])
    );
    assert_eq!(manifest.row(Table::Shares, 4), Some([13, 5, 0]));
    // The hash is the one the core gives the image's bytes.
    let [item, hash @ ..] = manifest.row::<5>(Table::Images, 0).unwrap();
    assert_eq!((item, Some(hash)), (1, digest(b"clock.elf")));
}

#[test]
fn a_machines_plan_is_what_its_source_says() {
    let bytes = compile("plan", None).unwrap().unwrap();
    let manifest = Manifest::new(&bytes).unwrap();
    let image = |item, content: &str| Image {
        item,
        hash: digest(content.as_bytes()).unwrap(),
    };
    let red = Plan {
        kernel: image(5, "Image"),
        initramfs: Some(image(8, "initramfs")),
        command_line: Some(image(9, "command_line")),
        processors: 2,
        ram: 0x400_0000,
        console: false,
        ends: false,
        disk: true,
        terminal: true,
        entropy: true,
        sockets: true,
        restarts: true,
        address: u64::from_le_bytes([2, 0x64, 0x6f, 0, 0, 1, 0, 0]),
        window: 0x100_0000,
        hears: true,
        common: 0,
        variables: true,
    };
    assert_eq!(manifest.plan(0), Some(red));
    let blue = Plan {
        initramfs: None,
        command_line: None,
        processors: 1,
        console: true,
        ends: true,
        disk: false,
        terminal: false,
        entropy: false,
        sockets: false,
        restarts: false,
        address: 0,
        variables: false,
        ..red
    };
    assert_eq!(manifest.plan(1), Some(blue));
    assert_eq!(manifest.plan(2), None);
    // Red's disk is two parts of the one that program 3 serves, and blue has none.
    assert_eq!(manifest.row(Table::Disks, 0), Some([3, 62_333_952]));
    let part = |first, count| Part {
        disk: 0,
        first,
        count,
        access: 0,
        changes: 0,
    };
    let red = [part(2048, 8_388_608), part(41_943_040, 4_194_304)];
    assert!(manifest.parts(0, Disk::Own).eq(red));
    // The disk for its firmware's variables is a third.
    assert!(manifest
        .parts(0, Disk::Variables)
        .eq([part(46_137_344, 2048)]));
    for disk in [Disk::Own, Disk::Variables] {
        assert_eq!(manifest.parts(1, disk).count(), 0);
    }
    // Red has sockets, and nobody that they reach.
    assert_eq!([0, 1].map(|machine| manifest.peers(machine)), [0, 0]);
}

#[test]
fn a_part_with_changes_may_say_that_it_is_not_only_read() {
    let count = "count = 4194304";
    let fresh = |name, more: &str| compile(name, Some((count, &format!("{count}{more}")))).unwrap();
    let bytes = fresh("fresh", ", changes = 50331648").unwrap();
    let manifest = Manifest::new(&bytes).unwrap();
    let part = manifest.parts(0, Disk::Own).nth(1).unwrap();
    assert_eq!((part.access, part.changes), (2, 50_331_648));
    assert_eq!(
        fresh("said", ", changes = 50331648, read_only = false"),
        Some(bytes)
    );
    assert_eq!(
        fresh("both", ", changes = 50331648, read_only = true"),
        None
    );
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
        (
            "poolless",
            (
                "base = 0x2080_0000\nlength = 0x20_0000\nuse = \"shareable\"",
                "base = 0x2080_0000\nlength = 0x20_0000\nuse = \"memory\"",
            ),
            Refusal::PoolMissing,
        ),
        (
            "group",
            ("02:64:6f:00:00:01", "03:64:6f:00:00:01"),
            Refusal::Address,
        ),
        (
            "past the end",
            ("sectors = 62333952", "sectors = 46139391"),
            Refusal::ExtentRange,
        ),
        (
            "small",
            ("count = 2048 }", "count = 2047 }"),
            Refusal::VariablesSize,
        ),
        (
            "other's",
            ("first = 46137344", "first = 46137343"),
            Refusal::SectorsShared,
        ),
        (
            "twice",
            ("first = 41943040", "first = 8390655"),
            Refusal::SectorsShared,
        ),
        (
            "seen",
            ("server = \"red-disk\"", "server = \"blue-monitor\""),
            Refusal::DiskAgainstFlow,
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
        ("address", ("02:64:6f:00:00:01", "02:64:6f:00:01")),
        ("unclaimed", ("unclaimed = \"end\"", "unclaimed = \"stop\"")),
        ("window", ("pictures = \"blue\"\n", "")),
        (
            "disk",
            (
                "of = \"card\", first = 2048",
                "of = \"cards\", first = 2048",
            ),
        ),
        ("missing", ("file = \"Image\"", "file = \"image\"")),
    ] {
        assert_eq!(compile(name, Some(change)).unwrap(), None, "{name}");
    }
}
