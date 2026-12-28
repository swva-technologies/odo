// SPDX-License-Identifier: MIT
//! Putting a guest's images in its RAM.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "clippy.toml allows them in tests, and that covers only the #[test] functions"
)]

use odo_core_device_tree::{NETWORK_POOL, NETWORK_POOL_SIZE, WINDOW_POOL};
use odo_core_sha256::digest;
use odo_kernel_loader::Work;
use odo_monitor::start::{prepare, Begin, Images, Refusal};
use odo_monitor::{Devices, Virtio, CONSOLE_BASE, DISTRIBUTOR_BASE, INTERFACE_BASE};
use odo_types::Ipa;

const RAM_BASE: u64 = 0x4000_0000;
/// The size of the disk's pool.
const POOL: u64 = 0x80_0000;
/// The size of the pool of a window.
const WINDOW: u64 = 0x20_0000;
const RAM_SIZE: usize = 0x100_0000;

/// A kernel whose header asks for the start of a block of 2 MiB and for 1 MiB of memory.
fn kernel() -> Vec<u8> {
    let mut file = vec![0xaa; 0x2000];
    let words: [u64; 8] = [0, 0, 0x10_0000, 0xa, 0, 0, 0, 0x644d_5241];
    for (to, word) in file.chunks_mut(8).zip(words) {
        to.copy_from_slice(&word.to_le_bytes());
    }
    file
}

/// Prepares a guest, in RAM that held something else.
fn start(change: impl Fn(&mut Images<'_>)) -> (Result<Begin, Refusal>, Vec<u8>) {
    let (kernel, initramfs) = (kernel(), [0x5a; 5000]);
    let mut images = Images {
        kernel: &kernel,
        kernel_hash: &digest(&kernel).unwrap(),
        initramfs: &initramfs,
        initramfs_hash: &digest(&initramfs).unwrap(),
        command_line: b"console=ttyAMA0",
        processors: 1,
        console: true,
        devices: Devices {
            disk: true,
            ..Devices::default()
        },
    };
    change(&mut images);
    let mut ram = vec![0x11; RAM_SIZE];
    let begin = prepare(&images, &mut ram, &mut Box::new(Work::new()));
    (begin, ram)
}

/// The big-endian word at an offset.
fn word(bytes: &[u8], at: usize) -> usize {
    let word = u32::from_be_bytes(bytes[at..at + 4].try_into().unwrap());
    usize::try_from(word).unwrap()
}

/// The value of the device tree's property of two words that comes after its name in the
/// tree's own table of names.
fn property(tree: &[u8], name: &[u8]) -> u64 {
    let names = &tree[word(tree, 12)..];
    let name = names.windows(name.len()).position(|w| w == name).unwrap();
    let at = (word(tree, 8)..tree.len())
        .step_by(4)
        .find(|at| [0, 4, 8].map(|i| word(tree, at + i)) == [3, 8, name])
        .unwrap();
    u64::from_be_bytes(tree[at + 12..at + 20].try_into().unwrap())
}

#[test]
fn the_images_and_the_tree_are_where_the_guest_looks() {
    let (begin, ram) = start(|_| {});
    let begin = begin.unwrap();
    let at = |address: Ipa| usize::try_from(address.raw() - RAM_BASE).unwrap();
    assert_eq!(ram[at(begin.entry)..][..0x2000], kernel());
    let tree = &ram[at(begin.tree)..];
    assert_eq!(word(tree, 0), 0xd00d_feed);
    let tree = &tree[..word(tree, 4)];
    assert!(tree.windows(16).any(|w| w == b"console=ttyAMA0\0"));
    let [first, last] = [&b"linux,initrd-start\0"[..], b"linux,initrd-end\0"]
        .map(|name| at(Ipa::new(property(tree, name))));
    assert_eq!(ram[first..last], [0x5a; 5000]);
}

#[test]
fn the_tree_names_the_devices_that_the_machine_has() {
    // The `reg` of the interrupt controller, the console, the devices and their pools.
    let controller = [DISTRIBUTOR_BASE.raw(), 0x1000, INTERFACE_BASE.raw(), 0x2000];
    let console = [CONSOLE_BASE.raw(), 0x1000];
    let registers = Virtio::ALL.map(|device| [device.registers().raw(), 0x1000]);
    let interrupts = Virtio::ALL.map(|device| device.interrupt() - 32);
    let pool = [RAM_BASE, POOL];
    let network_pool = [NETWORK_POOL.raw(), NETWORK_POOL_SIZE];
    let window_pool = [WINDOW_POOL.raw(), WINDOW];
    for shape in 0..24 {
        let has_console = shape & 1 != 0;
        let devices = Devices {
            disk: shape & 2 != 0,
            network: shape & 4 != 0,
            window: if shape < 8 { 0 } else { WINDOW },
            hears: shape >= 16,
        };
        let (begin, ram) = start(|images| {
            images.console = has_console;
            images.devices = devices;
        });
        let tree = &ram[usize::try_from(begin.unwrap().tree.raw() - RAM_BASE).unwrap()..];
        let tree = &tree[..word(tree, 4)];
        let says = |words: &[u64]| {
            let value: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
            tree.windows(value.len()).any(|w| w == value)
        };
        assert!(says(&controller));
        assert_eq!(says(&console), has_console);
        assert_eq!(says(&pool), devices.disk);
        assert_eq!(says(&network_pool), devices.network);
        assert_eq!(says(&window_pool), devices.window != 0);
        let shown = devices.window != 0;
        let has = [
            devices.disk,
            shown,
            devices.hears,
            devices.hears,
            devices.network,
        ];
        for ((registers, interrupt), has) in registers.iter().zip(interrupts).zip(has) {
            assert_eq!(says(registers), has);
            // A shared interrupt, its number, and that it is level-sensitive and active high.
            // Then comes the next property, of no bytes.
            let value: Vec<u8> = [0, interrupt, 4, 3, 0]
                .iter()
                .flat_map(|word| word.to_be_bytes())
                .collect();
            assert_eq!(tree.windows(value.len()).any(|w| w == value), has);
        }
    }
}

#[test]
fn nothing_the_guest_starts_from_is_in_a_pool() {
    let network_end = POOL + NETWORK_POOL_SIZE;
    for (network, window, end) in [
        (false, 0, network_end),
        (true, 0, network_end),
        (false, WINDOW, network_end + WINDOW),
        (true, WINDOW, network_end + WINDOW),
    ] {
        let (begin, ram) = start(|images| {
            images.devices.network = network;
            images.devices.window = window;
        });
        assert_eq!(begin.unwrap().entry.raw(), RAM_BASE + end);
        let pools = usize::try_from(end).unwrap();
        assert!(ram[..pools].iter().all(|byte| *byte == 0x11));
    }
    // Without a device there is no pool.
    let (begin, _) = start(|images| images.devices.disk = false);
    assert_eq!(begin.unwrap().entry.raw(), RAM_BASE);
}

#[test]
fn a_file_without_its_hash_is_not_started() {
    let (begin, ram) = start(|images| images.initramfs_hash = &[0; 4]);
    assert_eq!(begin, Err(Refusal::InitramfsHash));
    assert_eq!(ram, vec![0x11; RAM_SIZE]);
    let (begin, ram) = start(|images| images.kernel_hash = &[0; 4]);
    let refusal = Refusal::Kernel(odo_kernel_loader::Refusal::WrongHash);
    assert_eq!(begin, Err(refusal));
    assert_eq!(ram, vec![0x11; RAM_SIZE]);
}

#[test]
fn a_command_line_that_ends_early_is_not_started() {
    let (begin, _) = start(|images| images.command_line = b"a\0b");
    let refusal = odo_core_device_tree::Refusal::ZeroInCommandLine;
    assert_eq!(begin, Err(Refusal::Board(refusal)));
}
