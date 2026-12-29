// SPDX-License-Identifier: MIT
//! What a driver and what serves a virtio device see of each other.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "clippy.toml allows it in tests, and that covers only the #[test] functions"
)]

use odo_core_device_tree::{
    ENTROPY_POOL, NETWORK_POOL, SOCKET_POOL, TERMINAL_POOL, VARIABLES_POOL, WINDOW_POOL,
};
use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_system_register::IdRegister;
use odo_monitor::{
    Backends, Board, Capacity, Console, Devices, Exited, Interface, Machine, Offer, Progress,
    Queue, Reply, Turn, Unclaimed, Virtio, DISTRIBUTOR_BASE, QUEUES,
};
use odo_types::{Ipa, LinkAddress, OdoError, Untrusted, VcpuId};

const RAM: u64 = 0x4000_0000;
const POOL: u64 = 0x80_0000;
const SECTORS: u64 = 0x1_0000_0007;
/// Of the disk for the firmware's variables.
const FEW_SECTORS: u64 = 0x800;
const WINDOW: u64 = 0x40_0000;

/// A processor that accesses a word, and what it was offered.
#[derive(Default)]
struct Processor {
    write: bool,
    byte: bool,
    accessed: u64,
    operand: u64,
    offered: Vec<u32>,
}

impl Interface for Processor {
    fn progress(&self, _: u32) -> Progress {
        Progress::Offered
    }
    fn offer(&mut self, offer: Offer) {
        self.offered.push(offer.interrupt);
    }
    fn take_back(&mut self, interrupt: u32) {
        self.offered.retain(|offered| *offered != interrupt);
    }
    fn virtual_timer(&self) -> bool {
        false
    }
}

impl Exited for Processor {
    fn syndrome(&self) -> Untrusted<u64> {
        let width = if self.byte { 0 } else { 2 };
        let load = 0x24 << 26 | 1 << 25 | 1 << 24 | width << 22 | 0x07;
        Untrusted::new(load | u64::from(self.write) << 6)
    }
    fn accessed(&self) -> Untrusted<Ipa> {
        Untrusted::new(Ipa::new(self.accessed))
    }
    fn operand(&self) -> Untrusted<u64> {
        Untrusted::new(self.operand)
    }
    fn call(&self) -> Call {
        let [x0, x1, x2, x3] = [0; 4].map(Untrusted::new);
        Call { x0, x1, x2, x3 }
    }
    fn interrupted(&self) -> Interrupted {
        let [pc, status, syndrome, address, vector_table, control] = [0; 6].map(Untrusted::new);
        Interrupted {
            pc,
            status,
            syndrome,
            address,
            vector_table,
            control,
        }
    }
    fn identification(&self, _: IdRegister) -> u64 {
        0
    }
    fn count(&self) -> u64 {
        0
    }
    fn time(&self) -> u64 {
        1_800_000_000
    }
}

struct Silent;

impl Console for Silent {
    fn print(&mut self, _: u8) {}
}

/// What the devices were told, in order.
#[derive(Debug, PartialEq, Eq)]
enum Told {
    Start(Virtio, u64, [Option<Queue>; QUEUES]),
    Notify(Virtio, usize),
    Release(Virtio),
}

#[derive(Default)]
struct Record(Vec<Told>);

impl Backends for Record {
    fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; QUEUES]) {
        self.0.push(Told::Start(device, features, queues));
    }
    fn notify(&mut self, device: Virtio, queue: usize) {
        self.0.push(Told::Notify(device, queue));
    }
    fn release(&mut self, device: Virtio) {
        self.0.push(Told::Release(device));
    }
}

const ALL: Devices = Devices {
    disk: true,
    network: true,
    terminal: true,
    entropy: true,
    socket: true,
    window: WINDOW,
    hears: true,
    common: 0,
    variables: true,
};

const ADDRESS: LinkAddress = LinkAddress::new([2, 0x64, 0x6f, 1, 2, 3]);

fn machine(devices: Devices) -> Result<Machine, OdoError> {
    let board = Board {
        ram: 0x200_0000,
        processors: 1,
        console: false,
        devices,
        address: ADDRESS,
        number: 4,
        unclaimed: Unclaimed::Abort,
        restarts: false,
    };
    let capacity = Capacity {
        disk: SECTORS,
        variables: FEW_SECTORS,
    };
    Machine::new(&board, capacity, 0)
}

/// The guest's driver of one device, its machine and what serves it.
struct Guest {
    device: Virtio,
    machine: Machine,
    processor: Processor,
    told: Record,
}

impl Guest {
    /// A guest with every device, whose driver is this one's.
    fn new(device: Virtio) -> Self {
        Self::with(ALL, device)
    }

    fn with(devices: Devices, device: Virtio) -> Self {
        Self {
            device,
            machine: machine(devices).unwrap(),
            processor: Processor::default(),
            told: Record::default(),
        }
    }

    fn exit(&mut self, address: u64, write: Option<u64>) -> Reply {
        self.processor.write = write.is_some();
        self.processor.accessed = address;
        self.processor.operand = write.unwrap_or(0);
        self.machine
            .answer(VcpuId::new(0), &self.processor, &mut Silent, &mut self.told)
    }

    fn load(&mut self, offset: u64) -> u64 {
        match self.exit(self.device.registers().raw() + offset, None) {
            Reply::Resume {
                value: Some(value),
                advance: 4,
            } => value,
            _ => panic!("no value at {offset:#x}"),
        }
    }

    fn store_at(&mut self, address: u64, value: u64) {
        match self.exit(address, Some(value)) {
            Reply::Resume {
                value: None,
                advance: 4,
            } => {}
            _ => panic!("no write at {address:#x}"),
        }
    }

    fn store(&mut self, offset: u64, value: u64) {
        self.store_at(self.device.registers().raw() + offset, value);
    }

    fn store_byte(&mut self, offset: u64, value: u64) {
        self.processor.byte = true;
        self.store(offset, value);
        self.processor.byte = false;
    }

    /// The driver agrees to all that is offered.
    fn agree(&mut self) -> u64 {
        self.store(0x70, 1);
        self.store(0x70, 3);
        let mut features = 0;
        for half in [0, 1] {
            self.store(0x14, half);
            let offered = self.load(0x10);
            self.store(0x24, half);
            self.store(0x20, offered);
            features |= offered << (32 * half);
        }
        self.store(0x70, 11);
        assert_eq!(self.load(0x70), 11);
        features
    }

    /// The driver places its first queue, of 8 entries, at an address, and enables it.
    fn enable(&mut self, at: u64) -> bool {
        self.enable_one(0, at)
    }

    fn enable_one(&mut self, number: u64, at: u64) -> bool {
        self.store(0x30, number);
        self.store(0x38, 8);
        for (register, address) in [(0x80, at), (0x90, at + 0x80), (0xa0, at + 0x100)] {
            self.store(register, address & 0xffff_ffff);
            self.store(register + 4, address >> 32);
        }
        self.store(0x44, 1);
        self.load(0x44) == 1
    }

    /// The interrupts the processor is offered now.
    fn offered(&mut self) -> Vec<u32> {
        let turn = self.machine.settle(VcpuId::new(0), 0, &mut self.processor);
        assert_eq!(turn, Ok(Turn::Goes(None)));
        self.processor.offered.clone()
    }
}

fn queue(at: u64) -> Queue {
    Queue {
        size: 8,
        descriptors: Ipa::new(at),
        available: Ipa::new(at + 0x80),
        used: Ipa::new(at + 0x100),
    }
}

#[test]
fn the_driver_finds_a_disk_of_this_size() {
    let mut guest = Guest::new(Virtio::Disk);
    assert_eq!([0, 4, 8].map(|at| guest.load(at)), [0x7472_6976, 2, 2]);
    assert_eq!([0x100, 0x104].map(|at| guest.load(at)), [7, 1]);
    // The longest buffer, how many, and the size of a block.
    assert_eq!(
        [0x108, 0x10c, 0x114].map(|at| guest.load(at)),
        [0x1_0000, 62, 512]
    );
    // The configuration is the monitor's word, and past it are zeros.
    guest.store(0x100, 0);
    assert_eq!([0x100, 0x118, 0xffc].map(|at| guest.load(at)), [7, 0, 0]);
}

#[test]
fn each_device_says_what_it_is() {
    for (device, id, limits) in [
        (Virtio::Disk, 2, [64, 0, 0]),
        (Virtio::Screen, 16, [64, 64, 0]),
        (Virtio::Keyboard, 18, [64, 64, 0]),
        (Virtio::Pointer, 18, [64, 64, 0]),
        (Virtio::Network, 1, [64, 64, 0]),
        (Virtio::Terminal, 3, [64, 64, 0]),
        (Virtio::Entropy, 4, [64, 0, 0]),
        (Virtio::Socket, 19, [64; 3]),
    ] {
        let mut guest = Guest::new(device);
        assert_eq!(guest.load(8), id);
        for (number, limit) in (0..).zip(limits) {
            guest.store(0x30, number);
            assert_eq!(guest.load(0x34), limit);
        }
    }
}

#[test]
fn the_screen_is_one_and_never_changes() {
    let mut guest = Guest::new(Virtio::Screen);
    guest.store(0x104, 1);
    let words = [0x100, 0x104, 0x108, 0x10c].map(|at| guest.load(at));
    assert_eq!(words, [0, 0, 1, 0]);
}

#[test]
fn a_network_device_says_its_address_and_how_long_a_packet_can_be() {
    let mut guest = Guest::new(Virtio::Network);
    // The address, that the link is up, one pair of queues, and the longest packet.
    let expected = [0x016f_6402, 0x0001_0302, 1500 << 16 | 1, 0];
    for _ in [false, true] {
        let words = [0x100, 0x104, 0x108, 0x10c].map(|at| guest.load(at));
        assert_eq!(words, expected);
        // It is not the guest's to change.
        guest.store(0x100, 0xffff_ffff);
        guest.store_byte(0x103, 0xff);
    }
    // It offers these alone: no sums, no segments and no control queue.
    let features = guest.agree();
    assert_eq!(features & 0xff_ffff, 1 << 3 | 1 << 5 | 1 << 16);
}

#[test]
fn sockets_say_their_guests_number_and_offer_nothing_more() {
    let mut guest = Guest::new(Virtio::Socket);
    // Three more than the machine's place, in 8 bytes that are not the guest's to change.
    for _ in [false, true] {
        assert_eq!([0x100, 0x104, 0x108].map(|at| guest.load(at)), [7, 0, 0]);
        guest.store(0x100, 9);
    }
    assert_eq!(guest.agree() & 0xff_ffff, 0);
}

#[test]
fn a_console_says_how_large_it_is_and_random_numbers_say_nothing() {
    let mut guest = Guest::new(Virtio::Terminal);
    assert_eq!([0x100, 0x104].map(|at| guest.load(at)), [0x18_0050, 1]);
    // It offers its size, and neither more ports nor a way to print before it is started.
    assert_eq!(guest.agree() & 0xff_ffff, 1);
    let mut guest = Guest::new(Virtio::Entropy);
    assert_eq!([0x100, 0xffc].map(|at| guest.load(at)), [0, 0]);
    assert_eq!(guest.agree() & 0xff_ffff, 0);
}

#[test]
fn a_driver_asks_the_keyboard_and_the_pointer_what_they_are() {
    // What a load of four bytes gives of each name.
    for (device, name) in [
        (Virtio::Keyboard, *b"Odo keyboard"),
        (Virtio::Pointer, *b"Odo pointer\0"),
    ] {
        let mut guest = Guest::new(device);
        assert_eq!(guest.load(0x108), 0);
        // This driver asks with four bytes, which no device takes; Linux asks with one.
        guest.store(0x100, 1);
        assert_eq!(guest.load(0x100), 0);
        guest.store_byte(0x100, 1);
        let words = name.as_chunks::<4>().0.iter();
        let words: Vec<_> = words.map(|w| u64::from(u32::from_le_bytes(*w))).collect();
        assert_eq!([0x108, 0x10c, 0x110].map(|at| guest.load(at)), *words);
    }
}

#[test]
fn a_guest_has_registers_only_of_its_devices() {
    let none = Devices::default();
    let disk = Devices { disk: true, ..none };
    let network = Devices {
        network: true,
        ..none
    };
    let terminal = Devices {
        terminal: true,
        ..none
    };
    let entropy = Devices {
        entropy: true,
        ..none
    };
    let socket = Devices {
        socket: true,
        ..none
    };
    let variables = Devices {
        variables: true,
        ..none
    };
    let window = Devices {
        window: WINDOW,
        ..none
    };
    for (devices, has) in [
        (none, [false; 9]),
        (
            disk,
            [true, false, false, false, false, false, false, false, false],
        ),
        (
            window,
            [false, true, false, false, false, false, false, false, false],
        ),
        (
            network,
            [false, false, false, false, true, false, false, false, false],
        ),
        (
            terminal,
            [false, false, false, false, false, true, false, false, false],
        ),
        (
            entropy,
            [false, false, false, false, false, false, true, false, false],
        ),
        (
            socket,
            [false, false, false, false, false, false, false, true, false],
        ),
        (
            variables,
            [false, false, false, false, false, false, false, false, true],
        ),
        (
            Devices { disk: false, ..ALL },
            [false, true, true, true, true, true, true, true, true],
        ),
    ] {
        for (device, has) in Virtio::ALL.into_iter().zip(has) {
            let reply = Guest::with(devices, device).exit(device.registers().raw(), None);
            assert_eq!(matches!(reply, Reply::Resume { .. }), has, "{device:?}");
            assert_eq!(matches!(reply, Reply::Enter(_)), !has, "{device:?}");
        }
    }
}

#[test]
fn a_machine_has_room_for_its_pools_and_hears_only_with_a_window() {
    for (window, fits) in [(0xe0_0000, true), (0x100_0000, false), (u64::MAX, false)] {
        let devices = Devices { window, ..ALL };
        assert_eq!(machine(devices).is_ok(), fits, "{window:#x}");
    }
    let devices = Devices { window: 0, ..ALL };
    assert_eq!(machine(devices).err(), Some(OdoError::InvalidRange));
    // A common pool that is as large as RAM, then a page larger, then beside a window.
    // One for variables, of 2 MiB, comes before it.
    for (common, window, variables, fits) in [
        (0x200_0000, 0, false, true),
        (0x200_1000, 0, false, false),
        (0x100_0000, WINDOW, false, false),
        (0x1e0_0000, 0, true, true),
        (0x1e0_1000, 0, true, false),
    ] {
        let devices = Devices {
            disk: true,
            window,
            common,
            variables,
            ..Devices::default()
        };
        assert_eq!(machine(devices).is_ok(), fits, "{common:#x}");
    }
}

#[test]
fn devices_with_a_common_pool_reach_all_of_it_and_nothing_else() {
    let common = 0xb0_3000;
    let devices = Devices {
        disk: true,
        network: true,
        terminal: true,
        entropy: true,
        socket: true,
        common,
        ..Devices::default()
    };
    for device in [
        Virtio::Disk,
        Virtio::Network,
        Virtio::Terminal,
        Virtio::Entropy,
        Virtio::Socket,
    ] {
        let mut guest = Guest::with(devices, device);
        assert_eq!(guest.agree() >> 32, 3);
        for at in [RAM - 0x1000, RAM + common - 0x100, RAM + common] {
            assert!(!guest.enable(at), "{at:#x}");
        }
        assert!(guest.enable(RAM + common - 0x1000));
    }
}

#[test]
fn the_disk_for_variables_shares_its_pool_with_no_other_device() {
    const OWN: u64 = 0x20_0000;
    let common = 0xb0_3000;
    let devices = Devices {
        disk: true,
        common,
        variables: true,
        ..Devices::default()
    };
    // It comes before the common one.
    for (device, start, end) in [
        (Virtio::Variables, RAM, RAM + OWN),
        (Virtio::Disk, RAM + OWN, RAM + OWN + common),
    ] {
        for at in [start - 0x1000, end - 0x100, end] {
            let mut guest = Guest::with(devices, device);
            guest.agree();
            assert!(!guest.enable(at), "{at:#x}");
        }
        for at in [start, end - 0x1000] {
            let mut guest = Guest::with(devices, device);
            guest.agree();
            assert!(guest.enable(at), "{at:#x}");
        }
    }
}

#[test]
fn each_disk_says_its_own_size() {
    for (device, sectors) in [(Virtio::Disk, SECTORS), (Virtio::Variables, FEW_SECTORS)] {
        let mut guest = Guest::new(device);
        assert_eq!(guest.load(0x8), 2);
        assert_eq!(guest.load(0x100) | guest.load(0x104) << 32, sectors);
    }
}

#[test]
fn a_device_of_the_window_is_confined_to_the_windows_pool() {
    let window = WINDOW_POOL.raw();
    for device in [Virtio::Screen, Virtio::Keyboard, Virtio::Pointer] {
        let mut guest = Guest::new(device);
        let features = guest.agree();
        assert_eq!(features >> 32, 3);
        for at in [
            RAM,
            window - 0x1000,
            window + WINDOW,
            window + WINDOW - 0x100,
        ] {
            assert!(!guest.enable(at), "{at:#x}");
        }
        let (first, second) = (window, window + WINDOW - 0x1000);
        assert!(guest.enable_one(0, first));
        assert!(guest.enable_one(1, second));
        guest.store(0x70, 15);
        guest.store(0x50, 1);
        let queues = [Some(queue(first)), Some(queue(second)), None];
        let told = [
            Told::Start(device, features, queues),
            Told::Notify(device, 1),
        ];
        assert_eq!(guest.told.0, told);
        guest.store(0x70, 0);
        assert_eq!(guest.told.0.last(), Some(&Told::Release(device)));
    }
}

#[test]
fn a_small_device_is_confined_to_its_own_pool() {
    for (device, pool, end) in [
        (Virtio::Network, NETWORK_POOL, TERMINAL_POOL),
        (Virtio::Terminal, TERMINAL_POOL, ENTROPY_POOL),
        (Virtio::Entropy, ENTROPY_POOL, SOCKET_POOL),
        (Virtio::Socket, SOCKET_POOL, VARIABLES_POOL),
        (Virtio::Variables, VARIABLES_POOL, WINDOW_POOL),
    ] {
        let (pool, end) = (pool.raw(), end.raw());
        let mut guest = Guest::new(device);
        let features = guest.agree();
        assert_eq!(features >> 32, 3);
        for at in [RAM, pool - 0x1000, pool - 0x100, end - 0x100, end] {
            assert!(!guest.enable(at), "{at:#x}");
        }
        let (first, second) = (pool, end - 0x1000);
        assert!(guest.enable_one(0, first));
        // There is no second queue for random numbers, nor for a disk.
        let two = !matches!(device, Virtio::Entropy | Virtio::Variables);
        assert_eq!(guest.enable_one(1, second), two);
        guest.store(0x70, 15);
        let queues = [Some(queue(first)), two.then(|| queue(second)), None];
        let told = Told::Start(device, features, queues);
        assert_eq!(guest.told.0, [told]);
    }
}

#[test]
fn the_disk_is_given_the_queue_and_told_of_requests() {
    let mut guest = Guest::new(Virtio::Disk);
    let features = guest.agree();
    // It is confined to its pool, and follows Virtio 1.
    assert_eq!(features >> 32, 3);
    let last = RAM + POOL - 0x1000;
    assert!(guest.enable(last));
    guest.store(0x50, 0);
    // Nothing is said to it before the driver starts it.
    assert_eq!(guest.told.0, []);
    guest.store(0x70, 15);
    guest.store(0x50, 0);
    guest.store(0x50, 1);
    let queues = [Some(queue(last)), None, None];
    let told = [
        Told::Start(Virtio::Disk, features, queues),
        Told::Notify(Virtio::Disk, 0),
    ];
    assert_eq!(guest.told.0, told);
}

#[test]
fn a_queue_outside_the_pool_is_not_enabled() {
    let mut guest = Guest::new(Virtio::Disk);
    guest.agree();
    for at in [RAM + POOL, RAM + POOL - 0x100, RAM - 0x1000] {
        assert!(!guest.enable(at), "{at:#x}");
    }
    guest.store(0x70, 15);
    guest.store(0x50, 0);
    assert_eq!(guest.told.0, []);
}

#[test]
fn a_disk_started_without_a_queue_never_has_one() {
    let mut guest = Guest::new(Virtio::Disk);
    guest.agree();
    guest.store(0x70, 15);
    assert!(!guest.enable(RAM));
    guest.store(0x50, 0);
    assert_eq!(guest.told.0, []);
}

#[test]
fn a_reset_or_a_disabled_queue_is_let_go_of_once() {
    for (register, reads) in [(0x70, 0), (0x44, 0)] {
        let mut guest = Guest::new(Virtio::Disk);
        guest.agree();
        guest.enable(RAM);
        guest.store(0x70, 15);
        for _ in 0..2 {
            guest.store(register, 0);
            assert_eq!(guest.load(register), reads);
        }
        assert_eq!(guest.told.0.len(), 2);
        assert_eq!(guest.told.0.last(), Some(&Told::Release(Virtio::Disk)));
        // It hears no more of that queue.
        guest.store(0x50, 0);
        assert_eq!(guest.told.0.len(), 2);
    }
}

#[test]
fn an_answer_and_a_fault_interrupt_the_driver_until_it_knows() {
    for (device, interrupt) in Virtio::ALL.into_iter().zip((33..41).chain([42])) {
        let mut guest = Guest::new(device);
        let distributor = DISTRIBUTOR_BASE.raw();
        // The distributor passes the device's interrupt to the processor.
        guest.store_at(distributor, 1);
        guest.store_at(distributor + 0x104, 1 << (interrupt - 32));
        let targets = distributor + 0x800 + u64::from(interrupt & !3);
        guest.store_at(targets, 1 << (8 * (interrupt % 4)));
        guest.agree();
        guest.enable(match device {
            Virtio::Disk => RAM,
            Virtio::Network => NETWORK_POOL.raw(),
            Virtio::Terminal => TERMINAL_POOL.raw(),
            Virtio::Entropy => ENTROPY_POOL.raw(),
            Virtio::Socket => SOCKET_POOL.raw(),
            Virtio::Variables => VARIABLES_POOL.raw(),
            Virtio::Screen | Virtio::Keyboard | Virtio::Pointer => WINDOW_POOL.raw(),
        });
        guest.store(0x70, 15);
        assert_eq!(guest.offered(), []);
        guest.machine.answered(device);
        assert_eq!(guest.offered(), [interrupt]);
        assert_eq!(guest.load(0x60), 1);
        guest.store(0x64, 1);
        assert_eq!(guest.offered(), []);
        guest.machine.broken(device);
        assert_eq!(guest.load(0x70) & 0x40, 0x40);
        assert_eq!(guest.offered(), [interrupt]);
        // It is told nothing until the driver has reset it.
        guest.store(0x50, 0);
        assert_eq!(guest.told.0.len(), 1);
    }
}
