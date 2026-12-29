// SPDX-License-Identifier: MIT
//! Which interrupts a processor is offered, and when the monitor wants its next turn.
//! `odo-bench` checks what the guest then takes.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "clippy.toml allows it in tests, and that covers only the #[test] functions"
)]

use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_system_register::IdRegister;
use odo_monitor::{
    Board, Capacity, Console, Devices, End, Exited, Interface, Machine, NoBackends, Offer,
    Progress, Reply, Turn, Unclaimed, DISTRIBUTOR_BASE, WATCHDOG_BASE,
};
use odo_types::{Ipa, LinkAddress, Untrusted, VcpuId};

/// A processor and the interrupts it holds.
#[derive(Default)]
struct Processor {
    held: Vec<(u32, Progress)>,
    /// Whether the virtual timer's line is up.
    line: bool,
    syndrome: u64,
    accessed: u64,
    /// What a store writes, or a call asks for.
    operand: u64,
    /// The other registers of a call.
    arguments: [u64; 3],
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
        let [x1, x2, x3] = self.arguments.map(Untrusted::new);
        let x0 = Untrusted::new(self.operand);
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
    fn time(&self) -> u64 {
        0
    }
}

struct Silent;

impl Console for Silent {
    fn print(&mut self, _: u8) {}
}

/// Which of the timers' interrupts are which.
const VIRTUAL: u32 = 27;
const PHYSICAL: u32 = 30;

/// The exit of a power call.
const CALL: u64 = 0x16 << 26 | 1 << 25;

/// A guest with 2 MiB and no devices.
const BOARD: Board = Board {
    ram: 0x20_0000,
    processors: 1,
    console: false,
    devices: Devices {
        disk: false,
        network: false,
        terminal: false,
        entropy: false,
        socket: false,
        window: 0,
        hears: false,
        common: 0,
        variables: false,
    },
    address: LinkAddress::new([0; 6]),
    number: 0,
    unclaimed: Unclaimed::Abort,
    restarts: false,
};

struct Guest {
    machine: Machine,
    processors: Vec<Processor>,
    /// The one that does what comes next.
    now: usize,
}

impl Guest {
    /// One with so many processors that has switched its controller, and the first
    /// processor's timers' interrupts, on.
    fn new(processors: u32) -> Self {
        let board = Board {
            processors,
            ..BOARD
        };
        let machine = Machine::new(&board, Capacity::default(), 0).unwrap();
        let mut guest = Self {
            machine,
            processors: (0..processors).map(|_| Processor::default()).collect(),
            now: 0,
        };
        guest.store(0, 1);
        guest.store(0x100, 1 << VIRTUAL | 1 << PHYSICAL);
        guest
    }

    fn cpu(&self) -> VcpuId {
        VcpuId::new(self.now.try_into().unwrap())
    }

    /// The same guest, where another processor does what comes next.
    fn on(&mut self, now: usize) -> &mut Self {
        self.now = now;
        self
    }

    /// Exits.
    fn reply(&mut self, syndrome: u64, operand: u64) -> Reply {
        let cpu = self.cpu();
        let processor = &mut self.processors[self.now];
        (processor.syndrome, processor.operand) = (syndrome, operand);
        self.machine
            .answer(cpu, &*processor, &mut Silent, &mut NoBackends)
    }

    /// Exits, and gives what a load reads.
    fn exit(&mut self, syndrome: u64, operand: u64) -> Option<u64> {
        match self.reply(syndrome, operand) {
            Reply::Resume { value, .. } => value,
            _ => panic!("not resumed"),
        }
    }

    /// Makes a power call.
    fn call(&mut self, function: u64, arguments: [u64; 3]) -> Reply {
        self.processors[self.now].arguments = arguments;
        self.reply(CALL, function)
    }

    /// The processors that are due.
    fn due(&self) -> Vec<u32> {
        let all = 0..self.processors.len().try_into().unwrap();
        all.filter(|cpu| self.machine.is_due(VcpuId::new(*cpu)))
            .collect()
    }

    /// Accesses a word of the distributor.
    fn access(&mut self, offset: u64, store: bool, operand: u64) -> Option<u64> {
        self.processors[self.now].accessed = DISTRIBUTOR_BASE.raw() + offset;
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
        match self.turn(count) {
            Turn::Goes(delay) => delay,
            Turn::Ends(end) => panic!("{end:?}"),
        }
    }

    /// Settles at a count.
    fn turn(&mut self, count: u64) -> Turn {
        let cpu = self.cpu();
        self.machine
            .settle(cpu, count, &mut self.processors[self.now])
            .unwrap()
    }

    /// Writes a word of the watchdog, at the count of 1000.
    fn watchdog(&mut self, offset: u64, value: u64) -> Reply {
        self.processors[self.now].accessed = WATCHDOG_BASE.raw() + offset;
        self.reply(
            0x24 << 26 | 1 << 25 | 1 << 24 | 2 << 22 | 1 << 6 | 0x07,
            value,
        )
    }

    /// The guest gets on with an interrupt it holds.
    fn progress(&mut self, interrupt: u32, to: Progress) {
        let mut held = self.processors[self.now].held.iter_mut();
        held.find(|(held, _)| *held == interrupt).unwrap().1 = to;
    }

    /// The interrupts it holds and has not deactivated.
    fn held(&self) -> Vec<u32> {
        let held = self.processors[self.now].held.iter();
        held.filter(|(_, progress)| *progress != Progress::Done)
            .map(|(held, _)| *held)
            .collect()
    }
}

#[test]
fn the_emulated_timer_asks_for_a_turn_and_then_interrupts() {
    let mut guest = Guest::new(1);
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
fn a_guest_that_was_held_counts_on_from_where_it_was() {
    let mut guest = Guest::new(2);
    guest.timer(2, 1500);
    guest.timer(1, 1);
    assert_eq!(guest.settle(1000), Some(500));
    // Held from 1000 to 9000.
    guest.machine.resumed(8000);
    assert_eq!(guest.settle(9000), Some(500));
    assert_eq!(guest.settle(9500), None);
    assert_eq!(guest.held(), [PHYSICAL]);
    // So does a processor that starts after that, and one that starts again.
    let entry = [1, 0x4000_0000, 0];
    for _ in 0..2 {
        let started = guest.call(0xc400_0003, entry);
        assert!(matches!(started, Reply::Start { .. }));
        guest.machine.arrived(VcpuId::new(1));
        guest.on(1).timer(2, 2000);
        guest.timer(1, 1);
        assert_eq!(guest.settle(9500), Some(500));
        assert!(matches!(guest.call(0x8400_0002, [0; 3]), Reply::Stop));
        guest.on(0);
    }
}

#[test]
fn a_line_that_stays_up_is_offered_again_when_the_guest_is_done() {
    let mut guest = Guest::new(1);
    guest.processors[0].line = true;
    guest.settle(0);
    assert_eq!(guest.held(), [VIRTUAL]);
    assert_eq!((guest.load(0x200), guest.load(0x300)), (1 << VIRTUAL, 0));
    guest.progress(VIRTUAL, Progress::Active);
    assert_eq!(guest.load(0x300), 1 << VIRTUAL);
    // An interrupt that the guest works on is not taken back.
    guest.processors[0].line = false;
    guest.settle(0);
    assert_eq!(guest.held(), [VIRTUAL]);
    guest.processors[0].line = true;
    guest.progress(VIRTUAL, Progress::Done);
    guest.settle(0);
    assert_eq!(guest.held(), [VIRTUAL]);
    guest.processors[0].line = false;
    guest.progress(VIRTUAL, Progress::Done);
    guest.settle(0);
    assert!(guest.held().is_empty());
    assert_eq!((guest.load(0x200), guest.load(0x300)), (0, 0));
}

#[test]
fn a_more_urgent_interrupt_takes_the_place_of_the_least_urgent() {
    let mut guest = Guest::new(1);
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

/// Sends interrupt 3 to processor 1.
const TO_SECOND: u64 = 1 << 17 | 3;

#[test]
fn a_processor_interrupts_another_and_no_sending_is_lost() {
    let mut guest = Guest::new(2);
    guest.on(0).store(0xf00, TO_SECOND);
    assert_eq!(guest.due(), [1]);
    guest.on(1).settle(0);
    assert_eq!((guest.held(), guest.due()), (vec![3], vec![]));
    // Sent again before the second acknowledged the first: that is still one interrupt.
    guest.on(0).store(0xf00, TO_SECOND);
    guest.on(1).settle(0);
    guest.progress(3, Progress::Done);
    guest.settle(0);
    assert!(guest.held().is_empty());
    // Sent again after it did, which the monitor does not know: that is another.
    guest.on(0).store(0xf00, TO_SECOND);
    guest.on(1).settle(0);
    guest.progress(3, Progress::Active);
    guest.on(0).store(0xf00, TO_SECOND);
    guest.on(1).settle(0);
    guest.progress(3, Progress::Done);
    guest.settle(0);
    assert_eq!(guest.held(), [3]);
}

#[test]
fn an_interrupt_that_moves_is_never_with_two_processors() {
    const SHARED: u32 = 40;
    let mut guest = Guest::new(2);
    guest.store(0x104, 1 << 8);
    guest.store(0x828, 1);
    // Made pending by hand: no device of this board raises it.
    guest.store(0x204, 1 << 8);
    guest.settle(0);
    assert_eq!(guest.held(), [SHARED]);
    // The second takes it over, once the first has given it back.
    guest.store(0x828, 2);
    assert_eq!(guest.due(), [0]);
    guest.on(1).settle(0);
    assert!(guest.held().is_empty());
    guest.on(0).settle(0);
    assert_eq!((guest.held(), guest.due()), (vec![], vec![1]));
    guest.on(1).settle(0);
    assert_eq!(guest.held(), [SHARED]);
    // Sent back while the second handles it, and pending again: the first waits for the end.
    guest.progress(SHARED, Progress::Active);
    guest.settle(0);
    guest.on(0).store(0x204, 1 << 8);
    guest.store(0x828, 1);
    guest.settle(0);
    assert_eq!((guest.held(), guest.due()), (vec![], vec![]));
    guest.on(1).progress(SHARED, Progress::Done);
    guest.settle(0);
    assert_eq!((guest.held(), guest.due()), (vec![], vec![0]));
    guest.on(0).settle(0);
    assert_eq!(guest.held(), [SHARED]);
}

#[test]
fn processors_start_and_stop_each_with_its_own_timer() {
    const ON: u64 = 0xc400_0003;
    const OFF: u64 = 0x8400_0002;
    const STATE: u64 = 0xc400_0004;
    let mut guest = Guest::new(2);
    let state = |guest: &mut Guest| match guest.on(0).call(STATE, [1, 0, 0]) {
        Reply::Return(state) => state,
        _ => panic!("no state"),
    };
    assert_eq!(state(&mut guest), 1);
    assert!(matches!(
        guest.call(ON, [1, 0x4000_0100, 7]),
        Reply::Start { processor, entry, .. }
            if processor == VcpuId::new(1) && entry == Ipa::new(0x4000_0100)
    ));
    assert_eq!(state(&mut guest), 2);
    guest.machine.arrived(VcpuId::new(1));
    assert_eq!(state(&mut guest), 0);

    guest.on(1).timer(2, 1500);
    guest.timer(1, 1);
    assert_eq!(guest.settle(1000), Some(500));
    assert_eq!(guest.on(0).settle(1000), None);
    // It stops, and its timer with it.
    assert!(matches!(guest.on(1).call(OFF, [0; 3]), Reply::Stop));
    assert_eq!(guest.settle(1000), None);
    assert_eq!(state(&mut guest), 1);
    assert!(matches!(
        guest.on(0).call(OFF, [0; 3]),
        Reply::End(End::Shutdown)
    ));
}

#[test]
fn a_guest_that_does_not_pet_its_watchdog_is_warned_and_then_ends() {
    const WATCHDOG: u32 = 41;
    let mut guest = Guest::new(1);
    guest.store(0x104, 1 << (WATCHDOG - 32));
    guest.store(0x828, 1 << 8);
    assert_eq!(guest.settle(1000), None);
    assert!(matches!(guest.watchdog(8, 300), Reply::Resume { .. }));
    assert!(matches!(guest.watchdog(0, 1), Reply::Resume { .. }));
    assert_eq!(guest.settle(1000), Some(301));
    assert_eq!(guest.settle(1300), Some(1));
    assert_eq!(guest.held(), []);
    assert_eq!(guest.settle(1301), Some(301));
    assert_eq!(guest.held(), [WATCHDOG]);
    // The guest was held for a while meanwhile, which costs it none of its time.
    guest.machine.resumed(5000);
    assert_eq!(guest.settle(6601), Some(1));
    assert_eq!(guest.turn(6602), Turn::Ends(End::Hung));
}

#[test]
fn a_guest_that_hangs_cannot_save_itself() {
    let mut guest = Guest::new(1);
    let resumes = |reply| matches!(reply, Reply::Resume { .. });
    assert!(resumes(guest.watchdog(0, 1)));
    // In time, at the same count.
    assert!(resumes(guest.watchdog(0x1000, 0)));
    // Its time was over long before that count.
    assert!(resumes(guest.watchdog(0x10, 5)));
    assert!(matches!(guest.watchdog(0x1000, 0), Reply::End(End::Hung)));
}
