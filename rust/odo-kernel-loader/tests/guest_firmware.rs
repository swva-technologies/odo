// SPDX-License-Identifier: GPL-3.0-or-later
//! The pinned guest firmware loads as a kernel does.
//!
//! `scripts/check_guest_firmware.py build` makes the image and runs this test.

use odo_core_sha256::Digest;
use odo_kernel_loader::{load, Beside, Loaded, Refusal, Work};
use odo_types::Ipa;

const BASE: Ipa = Ipa::new(0x4000_0000);
/// The smallest RAM that lean-boot's platform contract allows.
const RAM: usize = 8 << 20;
/// The longest device tree, and no initial file system: the firmware reads a disk.
const BESIDE: Beside = Beside {
    initramfs: 0,
    tree: 2 << 20,
};

/// Loads an image into RAM that held something else.
fn load_firmware(image: &[u8], hash: &Digest) -> (Result<Loaded, Refusal>, Vec<u8>) {
    let mut ram = vec![0xa5; RAM];
    let loaded = load(image, hash, BASE, &mut ram, BESIDE, &mut Work::new());
    (loaded, ram)
}

/// A hash from its 64 hexadecimal digits.
fn parse(text: &str) -> Option<Digest> {
    let mut hash = [0; 4];
    for (word, at) in hash.iter_mut().zip([0, 16, 32, 48]) {
        // A digest's words hold the lowest byte first.
        *word = u64::from_str_radix(text.get(at..at + 16)?, 16)
            .ok()?
            .swap_bytes();
    }
    (text.len() == 64).then_some(hash)
}

#[test]
#[ignore = "needs the built firmware (Tier 3)"]
fn the_pinned_firmware_loads_into_the_smallest_guest() {
    let image = std::fs::read(std::env::var("GUEST_FIRMWARE").unwrap()).unwrap();
    let hash = parse(&std::env::var("GUEST_FIRMWARE_SHA256").unwrap()).unwrap();

    let (loaded, ram) = load_firmware(&image, &hash);
    let loaded = loaded.unwrap();
    // It may be placed at any 2 MiB boundary, so it goes to the first byte of RAM.
    assert_eq!(loaded.layout.kernel, BASE);
    assert_eq!(&ram[..image.len()], &image[..]);
    // The header asks for more than the file: zeroed data and the first stack.
    let asked = u64::from_le_bytes(image[16..24].try_into().unwrap());
    assert!(asked > loaded.length);
    assert!(loaded.layout.tree.raw() >= BASE.raw() + asked);

    let mut changed = image;
    *changed.last_mut().unwrap() ^= 1;
    assert_eq!(load_firmware(&changed, &hash).0, Err(Refusal::WrongHash));
}
