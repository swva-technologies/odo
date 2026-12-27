// SPDX-License-Identifier: MIT
//! Which interrupts a processor is offered, and when the monitor wants its next turn.
//! `odo-bench` checks what the guest then takes.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "clippy.toml allows it in tests, and that covers only the #[test] functions"
)]

use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_system_register::IdRegister;
use odo_monitor::{
    Console, Exited, Interface, Machine, NoDisk, Offer, Progress, Reply, Unclaimed,
    DISTRIBUTOR_BASE,
};
use odo_types::{Ipa, Untrusted};

/// A processor and the interrupts it holds.
#[derive(Default)]
struct Processor {
    held: Vec<(u32, Progress)>,
    /// Whether the virtual timer's line is up.
    line: bool,
    syndrome: u64,
    accessed: u64,
    operand: u64,
}

impl Interface for Processor {
    fn progress(&self, interrupt: u32) -> Progress {
        let mut held = self.held.iter();
        held.find(|(held, _)| *held == interrupt).unwrap().1
    }
    fn offer(&mut self, offer: Offer) {
        self.held
            .retain(|(_, progress)| *progress != Progress::Done);
        assert!(self.held.iter().all(|(held, _)| *held != offer.interrupt));
        self.held.push((offer.interrupt, Progress::Offered));
        assert!(self.held.len() <= 4);
    }
    fn take_back(&mut self, interrupt: u32) {
        assert_eq!(self.progress(interrupt), Progress::Offered);
        self.held.retain(|(held, _)| *held != interrupt);
    }
    fn virtual_timer(&self) -> bool {
        self.line
    }
}

impl Exited for Processor {
    fn syndrome(&self) -> Untrusted<u64> {
        Untrusted::new(self.syndrome)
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
        1000
    }
}

struct Silent;

impl Console for Silent {
    fn print(&mut self, _: u8) {}
}

/// Which of the timers' interrupts are which.
const VIRTUAL: u32 = 27;
const PHYSICAL: u32 = 30;

struct Guest {
    machine: Machine,
    processor: Processor,
}

impl Guest {
    /// One that has switched its controller and its timers' interrupts on.
    fn new() -> Self {
        let machine = Machine::new(0x20_0000, false, None, Unclaimed::Abort, 0).unwrap();
        let mut guest = Self {
            machine,
            processor: Processor::default(),
        };
        guest.store(0, 1);
        guest.store(0x100, 1 << VIRTUAL | 1 << PHYSICAL);
        guest
    }

    /// Exits, and gives what a load reads.
    fn exit(&mut self, syndrome: u64, operand: u64) -> Option<u64> {
        self.processor.syndrome = syndrome;
        self.processor.operand = operand;
        match self
            .machine
            .answer(&self.processor, &mut Silent, &mut NoDisk)
        {
            Reply::Resume { value, .. } => value,
            _ => panic!("not resumed"),
        }
    }

    /// Accesses a word of the distributor.
    fn access(&mut self, offset: u64, store: bool, operand: u64) -> Option<u64> {
        self.processor.accessed = DISTRIBUTOR_BASE.raw() + offset;
        let access = 0x24 << 26 | 1 << 25 | 1 << 24 | 2 << 22 | 0x07;
        self.exit(access | u64::from(store) << 6, operand)
    }

    fn load(&mut self, offset: u64) -> u64 {
        self.access(offset, false, 0).unwrap()
    }

    fn store(&mut self, offset: u64, value: u64) {
        assert_eq!(self.access(offset, true, value), None);
    }

    /// Writes a register of the physical timer: 1 is `CTL` and 2 is `CVAL`.
    fn timer(&mut self, register: u64, value: u64) {
        let write = 0x18 << 26 | 1 << 25 | 3 << 20 | register << 17 | 3 << 14 | 14 << 10 | 2 << 1;
        assert_eq!(self.exit(write, value), None);
    }

    /// Settles at a count, and gives when to do so again.
    fn settle(&mut self, count: u64) -> Option<u64> {
        self.machine.settle(count, &mut self.processor).unwrap()
    }

    /// The guest gets on with an interrupt it holds.
    fn progress(&mut self, interrupt: u32, to: Progress) {
        let mut held = self.processor.held.iter_mut();
        held.find(|(held, _)| *held == interrupt).unwrap().1 = to;
    }

    /// The interrupts it holds and has not deactivated.
    fn held(&self) -> Vec<u32> {
        let held = self.processor.held.iter();
        held.filter(|(_, progress)| *progress != Progress::Done)
            .map(|(held, _)| *held)
            .collect()
    }
}

#[test]
fn the_emulated_timer_asks_for_a_turn_and_then_interrupts() {
    let mut guest = Guest::new();
    assert_eq!(guest.settle(1000), None);
    guest.timer(2, 1500);
    guest.timer(1, 1);
    assert_eq!(guest.settle(1000), Some(500));
    assert_eq!(guest.settle(1499), Some(1));
    assert!(guest.held().is_empty());
    // Once it has fired, only the guest can change anything.
    assert_eq!(guest.settle(1500), None);
    assert_eq!(guest.held(), [PHYSICAL]);
    guest.timer(1, 0);
    assert_eq!(guest.settle(1501), None);
    assert!(guest.held().is_empty());
}

#[test]
fn a_line_that_stays_up_is_offered_again_when_the_guest_is_done() {
    let mut guest = Guest::new();
    guest.processor.line = true;
    guest.settle(0);
    assert_eq!(guest.held(), [VIRTUAL]);
    assert_eq!((guest.load(0x200), guest.load(0x300)), (1 << VIRTUAL, 0));
    guest.progress(VIRTUAL, Progress::Active);
    assert_eq!(guest.load(0x300), 1 << VIRTUAL);
    // An interrupt that the guest works on is not taken back.
    guest.processor.line = false;
    guest.settle(0);
    assert_eq!(guest.held(), [VIRTUAL]);
    guest.processor.line = true;
    guest.progress(VIRTUAL, Progress::Done);
    guest.settle(0);
    assert_eq!(guest.held(), [VIRTUAL]);
    guest.processor.line = false;
    guest.progress(VIRTUAL, Progress::Done);
    guest.settle(0);
    assert!(guest.held().is_empty());
    assert_eq!((guest.load(0x200), guest.load(0x300)), (0, 0));
}

#[test]
fn a_more_urgent_interrupt_takes_the_place_of_the_least_urgent() {
    let mut guest = Guest::new();
    // The higher the number, the more urgent.
    guest.store(0x400, 0xa0b0_c0d0);
    guest.store(0x404, 0x6070_8090);
    let send = |guest: &mut Guest, interrupt: u64| {
        guest.store(0xf00, 2 << 24 | interrupt);
        guest.settle(0);
    };
    for interrupt in 0..4 {
        send(&mut guest, interrupt);
    }
    assert_eq!(guest.held(), [0, 1, 2, 3]);
    guest.progress(0, Progress::Active);
    send(&mut guest, 5);
    // The guest has begun on 0, so 1 made room.
    assert_eq!(guest.held(), [0, 2, 3, 5]);
    send(&mut guest, 4);
    assert_eq!(guest.held(), [0, 3, 5, 4]);
    guest.progress(5, Progress::Done);
    guest.settle(0);
    assert_eq!(guest.held(), [0, 3, 4, 2]);
    // Each is still pending until the guest acknowledges it.
    assert_eq!((guest.load(0x200), guest.load(0x300)), (0b1_1110, 1));
}
