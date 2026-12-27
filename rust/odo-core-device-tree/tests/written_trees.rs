// SPDX-License-Identifier: MIT
//! Writes the device trees of some guests to files, for
//! `scripts/check_device_tree.py`, which says where and holds them against
//! Linux's bindings.

use std::env;
use std::fs;
use std::path::PathBuf;

use odo_core_device_tree::{write, Guest, LONGEST};
use odo_types::Ipa;

#[test]
#[ignore = "scripts/check_device_tree.py runs it"]
fn trees_are_written() {
    let directory = PathBuf::from(env::var_os("ODO_DEVICE_TREES").unwrap());
    let longest = "a".repeat(2047);
    for (name, processors, ram_size, start, end, command_line, console, disk) in [
        (
            "least",
            1,
            0x1000,
            0x4000_0000,
            0x4000_0000,
            "",
            false,
            false,
        ),
        (
            "most",
            8,
            0x7f_c000_0000,
            0x4080_0000,
            0x80_0000_0000,
            longest.as_str(),
            true,
            true,
        ),
        (
            "usual",
            4,
            0x1000_0000,
            0x4200_0000,
            0x4212_3456,
            "console=hvc0 root=/dev/vda",
            true,
            true,
        ),
    ] {
        let guest = Guest {
            processors,
            ram_size,
            initramfs: Ipa::new(start)..Ipa::new(end),
            command_line: command_line.as_bytes(),
            console,
            disk,
        };
        let mut buffer = [0; LONGEST];
        let tree = write(&guest, &mut buffer).unwrap();
        fs::write(directory.join(name).with_extension("dtb"), tree).unwrap();
    }
}
