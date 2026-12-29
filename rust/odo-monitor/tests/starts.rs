// SPDX-License-Identifier: MIT
//! Putting a guest's images in its RAM.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "clippy.toml allows them in tests, and that covers only the #[test] functions"
)]

use lean_sha256::digest;
use odo_core_device_tree::{
    ENTROPY_POOL, ENTROPY_POOL_SIZE, NETWORK_POOL, NETWORK_POOL_SIZE, SOCKET_POOL,
    SOCKET_POOL_SIZE, TERMINAL_POOL, TERMINAL_POOL_SIZE, VARIABLES_POOL, VARIABLES_POOL_SIZE,
    WINDOW_POOL,
};
use odo_kernel_loader::Work;
use odo_monitor::start::{prepare, Begin, File, Images, Refusal};
use odo_monitor::{
    Board, Devices, Unclaimed, Virtio, CLOCK_BASE, CONSOLE_BASE, DISTRIBUTOR_BASE, INTERFACE_BASE,
};
use odo_types::{Ipa, LinkAddress};

const RAM_BASE: u64 = 0x4000_0000;
/// The size of the disk's pool.
const POOL: u64 = 0x80_0000;
/// The size of the pool of a window.
const WINDOW: u64 = 0x20_0000;
const RAM_SIZE: usize = 0x160_0000;

/// A kernel whose header asks for the start of a block of 2 MiB and for 1 MiB of memory.
fn kernel() -> Vec<u8> {
    let mut file = vec![0xaa; 0x2000];
    let words: [u64; 8] = [0, 0, 0x10_0000, 0xa, 0, 0, 0, 0x644d_5241];
    for (to, word) in file.chunks_mut(8).zip(words) {
        to.copy_from_slice(&word.to_le_bytes());
    }
    file
}

/// A file with its own hash.
fn file(content: &[u8]) -> File<'_> {
    let hash = digest(content).unwrap();
    File { content, hash }
}

/// Prepares a guest, in RAM that held something else.
fn start(change: impl Fn(&mut Images<'_>, &mut Board)) -> (Result<Begin, Refusal>, Vec<u8>) {
    let (kernel, initramfs) = (kernel(), [0x5a; 5000]);
    let mut images = Images {
        kernel: file(&kernel),
        initramfs: Some(file(&initramfs)),
        command_line: Some(file(b"console=ttyAMA0")),
    };
    let mut board = Board {
        ram: RAM_SIZE.try_into().unwrap(),
        processors: 1,
        console: true,
        devices: Devices {
            disk: true,
            ..Devices::default()
        },
        address: LinkAddress::default(),
        number: 0,
        unclaimed: Unclaimed::Abort,
        restarts: false,
    };
    change(&mut images, &mut board);
    let mut ram = vec![0x11; RAM_SIZE];
    let begin = prepare(&images, &board, &mut ram, &mut Box::new(Work::new()));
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
    let (begin, ram) = start(|_, _| {});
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
    let clock = [CLOCK_BASE.raw(), 0x1000];
    let registers = Virtio::ALL.map(|device| [device.registers().raw(), 0x1000]);
    let interrupts = Virtio::ALL.map(|device| device.interrupt() - 32);
    let pool = [RAM_BASE, POOL];
    let network_pool = [NETWORK_POOL.raw(), NETWORK_POOL_SIZE];
    let terminal_pool = [TERMINAL_POOL.raw(), TERMINAL_POOL_SIZE];
    let entropy_pool = [ENTROPY_POOL.raw(), ENTROPY_POOL_SIZE];
    let socket_pool = [SOCKET_POOL.raw(), SOCKET_POOL_SIZE];
    let variables_pool = [VARIABLES_POOL.raw(), VARIABLES_POOL_SIZE];
    let window_pool = [WINDOW_POOL.raw(), WINDOW];
    for shape in 0..384 {
        let has_console = shape & 1 != 0;
        let devices = Devices {
            disk: shape & 2 != 0,
            network: shape & 4 != 0,
            terminal: shape & 8 != 0,
            entropy: shape & 16 != 0,
            socket: shape & 32 != 0,
            window: if shape % 192 < 64 { 0 } else { WINDOW },
            hears: shape % 192 >= 128,
            common: 0,
            variables: shape >= 192,
        };
        let (begin, ram) = start(|_, board| {
            board.console = has_console;
            board.devices = devices;
        });
        let tree = &ram[usize::try_from(begin.unwrap().tree.raw() - RAM_BASE).unwrap()..];
        let tree = &tree[..word(tree, 4)];
        let says = |words: &[u64]| {
            let value: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
            tree.windows(value.len()).any(|w| w == value)
        };
        assert!(says(&controller));
        assert!(says(&clock));
        assert_eq!(says(&console), has_console);
        // The kernel is told to write there.
        assert_eq!(
            tree.windows(16).any(|w| w == b"/serial@9000000\0"),
            has_console
        );
        assert_eq!(says(&pool), devices.disk);
        assert_eq!(says(&network_pool), devices.network);
        assert_eq!(says(&terminal_pool), devices.terminal);
        assert_eq!(says(&entropy_pool), devices.entropy);
        assert_eq!(says(&socket_pool), devices.socket);
        assert_eq!(says(&variables_pool), devices.variables);
        // The operating system is to leave that disk to its firmware.
        assert_eq!(
            tree.windows(9).any(|w| w == b"reserved\0"),
            devices.variables
        );
        assert_eq!(says(&window_pool), devices.window != 0);
        let shown = devices.window != 0;
        let has = [
            devices.disk,
            shown,
            devices.hears,
            devices.hears,
            devices.network,
            devices.terminal,
            devices.entropy,
            devices.socket,
            devices.variables,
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
    let others = WINDOW_POOL.raw() - RAM_BASE;
    let one = Devices::default();
    for (devices, end) in [
        (Devices { disk: true, ..one }, others),
        (
            Devices {
                network: true,
                ..one
            },
            others,
        ),
        (
            Devices {
                terminal: true,
                ..one
            },
            others,
        ),
        (
            Devices {
                entropy: true,
                ..one
            },
            others,
        ),
        (
            Devices {
                socket: true,
                ..one
            },
            others,
        ),
        (
            Devices {
                variables: true,
                ..one
            },
            others,
        ),
        (
            Devices {
                window: WINDOW,
                ..one
            },
            others + WINDOW,
        ),
    ] {
        let (begin, ram) = start(|_, board| board.devices = devices);
        assert_eq!(begin.unwrap().entry.raw(), RAM_BASE + end);
        let pools = usize::try_from(end).unwrap();
        assert!(ram[..pools].iter().all(|byte| *byte == 0x11));
    }
    // Without a device there is no pool.
    let (begin, _) = start(|_, board| board.devices.disk = false);
    assert_eq!(begin.unwrap().entry.raw(), RAM_BASE);
}

#[test]
fn a_common_pool_takes_the_place_of_the_others() {
    let common = 0x40_3000;
    let (begin, ram) = start(|_, board| {
        board.devices.network = true;
        board.devices.common = common;
    });
    let Begin { entry, tree } = begin.unwrap();
    // The kernel is at the first block of 2 MiB beyond it.
    assert_eq!(entry.raw(), RAM_BASE + 0x60_0000);
    let pool = usize::try_from(common).unwrap();
    assert!(ram[..pool].iter().all(|byte| *byte == 0x11));
    let tree = &ram[usize::try_from(tree.raw() - RAM_BASE).unwrap()..];
    let tree = &tree[..word(tree, 4)];
    // The firmware is told to leave it alone, in the one entry before the zeros that end them.
    let reserved: Vec<u8> = [RAM_BASE, common, 0, 0]
        .iter()
        .flat_map(|w| w.to_be_bytes())
        .collect();
    assert_eq!(tree[40..72], reserved);
    let has = |text: &[u8]| {
        tree.windows(text.len())
            .filter(|part| *part == text)
            .count()
    };
    assert_eq!(has(b"restricted-dma-pool"), 0);
    // Both devices name the bus that reaches it.
    assert_eq!(has(b"dma-mem\0"), 2);
    assert_eq!(has(b"dma-bus\0"), 1);
}

#[test]
fn a_file_without_its_hash_is_not_started() {
    let wrong = |file: &mut File<'_>| file.hash = [0; 4];
    for (which, refusal) in [
        Refusal::Kernel(odo_kernel_loader::Refusal::WrongHash),
        Refusal::InitramfsHash,
        Refusal::CommandLineHash,
    ]
    .into_iter()
    .enumerate()
    {
        let (begin, ram) = start(|images, _| {
            let Images {
                kernel,
                initramfs,
                command_line,
            } = images;
            wrong(
                [
                    kernel,
                    initramfs.as_mut().unwrap(),
                    command_line.as_mut().unwrap(),
                ][which],
            );
        });
        assert_eq!(begin, Err(refusal));
        assert_eq!(ram, vec![0x11; RAM_SIZE]);
    }
}

#[test]
fn a_guest_may_have_only_a_kernel() {
    let (begin, ram) = start(|images, _| {
        images.initramfs = None;
        images.command_line = None;
    });
    let tree = &ram[usize::try_from(begin.unwrap().tree.raw() - RAM_BASE).unwrap()..];
    let [first, last] =
        [&b"linux,initrd-start\0"[..], b"linux,initrd-end\0"].map(|name| property(tree, name));
    assert_eq!(first, last);
}

#[test]
fn ram_of_another_size_than_the_boards_is_refused() {
    let (begin, ram) = start(|_, board| board.ram += 0x1000);
    assert_eq!(begin, Err(Refusal::Ram));
    assert_eq!(ram, vec![0x11; RAM_SIZE]);
}

#[test]
fn a_command_line_that_ends_early_is_not_started() {
    let (begin, _) = start(|images, _| images.command_line = Some(file(b"a\0b")));
    let refusal = odo_core_device_tree::Refusal::ZeroInCommandLine;
    assert_eq!(begin, Err(Refusal::Board(refusal)));
}
