// SPDX-License-Identifier: MIT
//! Writes the device trees of some guests to files, for
//! `scripts/check_device_tree.py`, which says where and holds them against
//! Linux's bindings.

use std::env;
use std::fs;
use std::path::PathBuf;

use odo_core_device_tree::{write, Devices, Guest, LONGEST, RAM_BASE};
use odo_types::Ipa;

#[test]
#[ignore = "scripts/check_device_tree.py runs it"]
fn trees_are_written() {
    let directory = PathBuf::from(env::var_os("ODO_DEVICE_TREES").unwrap());
    let longest = "a".repeat(2047);
    let usual = Guest {
        processors: 4,
        ram_size: 0x1000_0000,
        initramfs: Ipa::new(0x4200_0000)..Ipa::new(0x4212_3456),
        command_line: b"console=hvc0 root=/dev/vda",
        console: true,
        devices: Devices {
            disk: true,
            network: true,
            window: 0x100_0000,
            hears: true,
            common: 0,
        },
    };
    let least = Guest {
        processors: 1,
        ram_size: 0x1000,
        initramfs: RAM_BASE..RAM_BASE,
        command_line: b"",
        console: false,
        devices: Devices::default(),
    };
    let most = Guest {
        processors: 8,
        ram_size: 0x7f_c000_0000,
        initramfs: Ipa::new(0x80a0_0000)..Ipa::new(0x80_0000_0000),
        command_line: longest.as_bytes(),
        devices: Devices {
            window: 0x4000_0000,
            ..usual.devices
        },
        ..usual
    };
    let with = |disk, network, window| Guest {
        devices: Devices {
            disk,
            network,
            window,
            hears: false,
            common: 0,
        },
        ..usual.clone()
    };
    let common = Guest {
        ram_size: 0x4000_0000,
        initramfs: Ipa::new(0x4300_0000)..Ipa::new(0x4312_3456),
        devices: Devices {
            common: 0x240_0000,
            ..with(true, true, 0).devices
        },
        ..usual.clone()
    };
    for (name, guest) in [
        ("common", &common),
        ("least", &least),
        ("most", &most),
        ("usual", &usual),
        ("disk", &with(true, false, 0)),
        ("network", &with(false, true, 0)),
        ("window", &with(false, false, 0x100_0000)),
    ] {
        let mut buffer = [0; LONGEST];
        let tree = write(guest, &mut buffer).unwrap();
        fs::write(directory.join(name).with_extension("dtb"), tree).unwrap();
    }
}
