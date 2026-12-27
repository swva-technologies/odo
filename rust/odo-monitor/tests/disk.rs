// SPDX-License-Identifier: MIT
//! What a driver and what serves the disk see of each other.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "clippy.toml allows it in tests, and that covers only the #[test] functions"
)]

use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_system_register::IdRegister;
use odo_monitor::{
    Console, Disk, Exited, Interface, Machine, Offer, Progress, Queue, Reply, Unclaimed, DISK_BASE,
    DISTRIBUTOR_BASE,
};
use odo_types::{Ipa, Untrusted, VcpuId};

const RAM: u64 = 0x4000_0000;
const POOL: u64 = 0x80_0000;
const SECTORS: u64 = 0x1_0000_0007;
const INTERRUPT: u32 = 33;

/// A processor that accesses a word, and what it was offered.
#[derive(Default)]
struct Processor {
    write: bool,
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
        let load = 0x24 << 26 | 1 << 25 | 1 << 24 | 2 << 22 | 0x07;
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
}

struct Silent;

impl Console for Silent {
    fn print(&mut self, _: u8) {}
}

/// What the disk was told, in order.
#[derive(Debug, PartialEq, Eq)]
enum Told {
    Start(u64, Queue),
    Notify,
    Release,
}

#[derive(Default)]
struct Record(Vec<Told>);

impl Disk for Record {
    fn start(&mut self, features: u64, queue: &Queue) {
        self.0.push(Told::Start(features, *queue));
    }
    fn notify(&mut self) {
        self.0.push(Told::Notify);
    }
    fn release(&mut self) {
        self.0.push(Told::Release);
    }
}

/// A guest's driver, its machine and its disk.
struct Guest {
    machine: Machine,
    processor: Processor,
    disk: Record,
}

impl Guest {
    fn new(disk: Option<u64>) -> Self {
        Self {
            machine: Machine::new(0x200_0000, 1, false, disk, Unclaimed::Abort, 0).unwrap(),
            processor: Processor::default(),
            disk: Record::default(),
        }
    }

    fn exit(&mut self, address: u64, write: Option<u64>) -> Reply {
        self.processor.write = write.is_some();
        self.processor.accessed = address;
        self.processor.operand = write.unwrap_or(0);
        self.machine
            .answer(VcpuId::new(0), &self.processor, &mut Silent, &mut self.disk)
    }

    fn load(&mut self, offset: u64) -> u64 {
        match self.exit(DISK_BASE.raw() + offset, None) {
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
        self.store_at(DISK_BASE.raw() + offset, value);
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

    /// The driver places its queue of 8 entries at an address, and enables it.
    fn enable(&mut self, at: u64) -> bool {
        self.store(0x30, 0);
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
        self.machine
            .settle(VcpuId::new(0), 0, &mut self.processor)
            .unwrap();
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
    let mut guest = Guest::new(Some(SECTORS));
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
fn a_guest_without_a_disk_has_no_registers_there() {
    let mut guest = Guest::new(None);
    let reply = guest.exit(DISK_BASE.raw(), None);
    assert!(matches!(reply, Reply::Enter(_)));
}

#[test]
fn the_disk_is_given_the_queue_and_told_of_requests() {
    let mut guest = Guest::new(Some(SECTORS));
    let features = guest.agree();
    // It is confined to its pool, and follows Virtio 1.
    assert_eq!(features >> 32, 3);
    let last = RAM + POOL - 0x1000;
    assert!(guest.enable(last));
    guest.store(0x50, 0);
    // Nothing is said to it before the driver starts it.
    assert_eq!(guest.disk.0, []);
    guest.store(0x70, 15);
    guest.store(0x50, 0);
    guest.store(0x50, 1);
    let told = [Told::Start(features, queue(last)), Told::Notify];
    assert_eq!(guest.disk.0, told);
}

#[test]
fn a_queue_outside_the_pool_is_not_enabled() {
    let mut guest = Guest::new(Some(SECTORS));
    guest.agree();
    for at in [RAM + POOL, RAM + POOL - 0x100, RAM - 0x1000] {
        assert!(!guest.enable(at), "{at:#x}");
    }
    guest.store(0x70, 15);
    guest.store(0x50, 0);
    assert_eq!(guest.disk.0, []);
}

#[test]
fn a_disk_started_without_a_queue_never_has_one() {
    let mut guest = Guest::new(Some(SECTORS));
    guest.agree();
    guest.store(0x70, 15);
    assert!(!guest.enable(RAM));
    guest.store(0x50, 0);
    assert_eq!(guest.disk.0, []);
}

#[test]
fn a_reset_or_a_disabled_queue_is_let_go_of_once() {
    for (register, reads) in [(0x70, 0), (0x44, 0)] {
        let mut guest = Guest::new(Some(SECTORS));
        guest.agree();
        guest.enable(RAM);
        guest.store(0x70, 15);
        for _ in 0..2 {
            guest.store(register, 0);
            assert_eq!(guest.load(register), reads);
        }
        assert_eq!(guest.disk.0.len(), 2);
        assert_eq!(guest.disk.0.last(), Some(&Told::Release));
        // It hears no more of that queue.
        guest.store(0x50, 0);
        assert_eq!(guest.disk.0.len(), 2);
    }
}

#[test]
fn an_answer_and_a_fault_interrupt_the_driver_until_it_knows() {
    let mut guest = Guest::new(Some(SECTORS));
    let distributor = DISTRIBUTOR_BASE.raw();
    // The distributor passes the disk's interrupt to the processor.
    guest.store_at(distributor, 1);
    guest.store_at(distributor + 0x104, 1 << (INTERRUPT - 32));
    guest.store_at(distributor + 0x820, 1 << 8);
    guest.agree();
    guest.enable(RAM);
    guest.store(0x70, 15);
    assert_eq!(guest.offered(), []);
    guest.machine.disk_answered();
    assert_eq!(guest.offered(), [INTERRUPT]);
    assert_eq!(guest.load(0x60), 1);
    guest.store(0x64, 1);
    assert_eq!(guest.offered(), []);
    guest.machine.disk_broken();
    assert_eq!(guest.load(0x70) & 0x40, 0x40);
    assert_eq!(guest.offered(), [INTERRUPT]);
    // It is told nothing until the driver has reset it.
    guest.store(0x50, 0);
    assert_eq!(guest.disk.0.len(), 1);
}
