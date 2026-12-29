// SPDX-License-Identifier: MIT
//! Which reply each kind of exit gets.  `odo-bench` checks what the guest then sees.

#![allow(
    clippy::unwrap_used,
    reason = "clippy.toml allows it in tests, and that covers only the #[test] functions"
)]

use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_system_register::IdRegister;
use odo_monitor::{
    Board, Capacity, Console, Devices, End, Exited, Interface, Machine, NoBackends, Offer,
    Progress, Reply, Unclaimed, CLOCK_BASE, CONSOLE_BASE, DISTRIBUTOR_BASE,
};
use odo_types::{Ipa, LinkAddress, OdoError, Untrusted, VcpuId};

/// A processor that exited with this syndrome at this address, whose other registers all
/// hold `operand`.
struct Processor {
    syndrome: u64,
    accessed: u64,
    operand: u64,
}

/// It is offered nothing.
impl Interface for Processor {
    fn progress(&self, _: u32) -> Progress {
        Progress::Done
    }
    fn offer(&mut self, _: Offer) {}
    fn take_back(&mut self, _: u32) {}
    fn virtual_timer(&self) -> bool {
        false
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
        let [x0, x1, x2, x3] = [self.operand, 0, 0, 0].map(Untrusted::new);
        Call { x0, x1, x2, x3 }
    }
    fn interrupted(&self) -> Interrupted {
        let [pc, status, syndrome, address, vector_table, control] =
            [0, 5, self.syndrome, self.accessed, 0, 0].map(Untrusted::new);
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
        1_800_000_000
    }
}

#[derive(Default)]
struct Printed(Vec<u8>);

impl Console for Printed {
    fn print(&mut self, byte: u8) {
        self.0.push(byte);
    }
}

/// A guest with 2 MiB and no devices.
const BOARD: Board = Board {
    ram: 0x20_0000,
    processors: 1,
    console: true,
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

/// A reply in words that can be compared, and what was printed.
type Said = (&'static str, Option<u64>, u8, Vec<u8>);

/// What a new machine replies to one exit.
fn reply(console: bool, unclaimed: Unclaimed, syndrome: u64, accessed: u64, operand: u64) -> Said {
    let board = Board {
        console,
        unclaimed,
        ..BOARD
    };
    let mut machine = Machine::new(&board, Capacity::default(), 0).unwrap();
    let from = Processor {
        syndrome,
        accessed,
        operand,
    };
    let mut printed = Printed::default();
    let (what, value, advance) =
        match machine.answer(VcpuId::new(0), &from, &mut printed, &mut NoBackends) {
            Reply::Resume { value, advance } => ("resume", value, advance),
            Reply::Return(value) => ("return", Some(value), 0),
            Reply::Hold => ("hold", None, 0),
            Reply::Enter(_) => ("enter", None, 0),
            Reply::Start { .. } => ("start", None, 0),
            Reply::Stop => ("stop", None, 0),
            Reply::End(End::Shutdown) => ("shutdown", None, 0),
            Reply::End(End::Reset) => ("reset", None, 0),
            Reply::End(End::Unclaimed) => ("unclaimed", None, 0),
            Reply::End(End::Unexpected) => ("unexpected", None, 0),
            Reply::End(End::Hung) => ("hung", None, 0),
        };
    (what, value, advance, printed.0)
}

/// The same, for a guest with a console that takes an abort where nothing is.
fn usual(syndrome: u64, accessed: u64, operand: u64) -> Said {
    reply(true, Unclaimed::Abort, syndrome, accessed, operand)
}

/// A translation fault at level 3 by an access of a register: a load of a word.
const LOAD: u64 = 0x24 << 26 | 1 << 25 | 1 << 24 | 2 << 22 | 0x07;
/// The bit that makes it a store.
const STORE: u64 = 1 << 6;
/// The bit that says the syndrome describes the access.
const DESCRIBED: u64 = 1 << 24;

const DATA: u64 = CONSOLE_BASE.raw();
const FLAGS: u64 = DATA + 0x18;
const RAM: u64 = 0x4000_0000;

#[test]
fn the_console_prints_and_is_idle() {
    let printed = usual(LOAD | STORE, DATA, 0x1234_5641);
    assert_eq!(printed, ("resume", None, 4, b"A".to_vec()));
    assert_eq!(usual(LOAD, FLAGS, 0), ("resume", Some(0x90), 4, vec![]));
    // Another register takes a write and prints nothing.
    let other = usual(LOAD | STORE, FLAGS, 0x41);
    assert_eq!(other, ("resume", None, 4, vec![]));
}

#[test]
fn the_interrupt_controller_answers_its_registers() {
    let distributor = DISTRIBUTOR_BASE.raw();
    // Two blocks of 32 interrupts, and one processor.
    let kind = usual(LOAD, distributor + 4, 0);
    assert_eq!(kind, ("resume", Some(1), 4, vec![]));
    assert_eq!(
        usual(LOAD | STORE, distributor, 1),
        ("resume", None, 4, vec![])
    );
    // It ends after a page.
    assert_eq!(usual(LOAD, distributor + 0x1000, 0).0, "enter");
}

#[test]
fn every_guest_has_a_clock_of_its_own_to_set() {
    let clock = CLOCK_BASE.raw();
    assert_eq!(
        reply(false, Unclaimed::Abort, LOAD, clock, 0),
        ("resume", Some(1_800_000_000), 4, vec![])
    );
    let mut machines = [0; 2].map(|_| Machine::new(&BOARD, Capacity::default(), 0).unwrap());
    let mut exit = |machine: usize, syndrome, accessed, operand| {
        let from = Processor {
            syndrome,
            accessed,
            operand,
        };
        let (cpu, mut printed) = (VcpuId::new(0), Printed::default());
        match machines[machine].answer(cpu, &from, &mut printed, &mut NoBackends) {
            Reply::Resume { value, advance: 4 } => value,
            _ => None,
        }
    };
    assert_eq!(exit(0, LOAD | STORE, clock + 8, 7), None);
    assert_eq!(exit(0, LOAD, clock, 0), Some(7));
    assert_eq!(exit(1, LOAD, clock, 0), Some(1_800_000_000));
}

#[test]
fn a_guest_without_a_console_cannot_print() {
    let said = reply(false, Unclaimed::Abort, LOAD | STORE, DATA, 0x41);
    assert_eq!(said, ("enter", None, 0, vec![]));
}

#[test]
fn what_nothing_answers_is_the_guests_or_stops_it() {
    let refused = [
        // Nothing is there, or it is RAM, which the kernel should have mapped.
        (LOAD, 0x1000),
        (LOAD, RAM),
        // It crosses the console's end, or no register describes it.
        (LOAD, DATA + 0xffe),
        (LOAD & !DESCRIBED, FLAGS),
        // The guest's own tables are there, or it cleans a cache line.
        (LOAD | 1 << 7, FLAGS),
        (LOAD | STORE | 1 << 8, FLAGS),
        // A fetch.
        (0x20 << 26 | 1 << 25 | 0x07, FLAGS),
    ];
    for (syndrome, accessed) in refused {
        for (unclaimed, what) in [(Unclaimed::Abort, "enter"), (Unclaimed::Stop, "unclaimed")] {
            let said = reply(true, unclaimed, syndrome, accessed, 0x41);
            assert_eq!(said, (what, None, 0, vec![]), "{syndrome:#x} {accessed:#x}");
        }
    }
}

#[test]
fn a_power_call_does_what_it_says() {
    let call = |function| usual(0x16 << 26 | 1 << 25, 0, function).0;
    assert_eq!(
        usual(0x16 << 26 | 1 << 25, 0, 0x8400_0000),
        ("return", Some(0x1_0001), 0, vec![])
    );
    assert_eq!(call(0xc400_0001), "hold");
    // The only processor switches itself off.
    assert_eq!(call(0x8400_0002), "shutdown");
    assert_eq!(call(0x8400_0008), "shutdown");
    assert_eq!(call(0x8400_0009), "reset");
}

/// The syndrome of an access to a system register by `X0`.
fn register(op0: u64, op1: u64, crn: u64, crm: u64, op2: u64, read: bool) -> u64 {
    0x18 << 26
        | 1 << 25
        | op0 << 20
        | op2 << 17
        | op1 << 14
        | crn << 10
        | crm << 1
        | u64::from(read)
}

#[test]
fn a_system_register_is_emulated_or_undefined() {
    let said = |syndrome| usual(syndrome, 0, 7);
    // `CNTPCT_EL0`, and a write of `CNTP_CVAL_EL0`.
    let count = register(3, 3, 14, 0, 1, true);
    assert_eq!(said(count), ("resume", Some(1000), 4, vec![]));
    let compare = register(3, 3, 14, 2, 2, false);
    assert_eq!(said(compare), ("resume", None, 4, vec![]));
    // `MDSCR_EL1` reads as zero, and `PMCR_EL0` is not there.
    let debug = register(2, 0, 0, 2, 2, true);
    assert_eq!(said(debug), ("resume", Some(0), 4, vec![]));
    let monitor = register(3, 3, 9, 12, 0, true);
    assert_eq!(said(monitor), ("enter", None, 0, vec![]));
}

#[test]
fn other_exits_are_the_guests_or_not_the_monitors() {
    // `SMC`, an AArch32 program's coprocessor access, and a class that no guest can raise.
    for class in [0x17, 0x03, 0x3f] {
        assert_eq!(usual(class << 26, 0, 0).0, "enter", "{class:#x}");
    }
    // `WFI`, FP, a system error: the kernel's to answer.
    for class in [0x01, 0x07, 0x2f] {
        assert_eq!(usual(class << 26, 0, 0).0, "unexpected", "{class:#x}");
    }
}

#[test]
fn ram_that_is_no_whole_page_is_refused() {
    let machine = |ram| {
        let board = Board { ram, ..BOARD };
        Machine::new(&board, Capacity::default(), 0).map(|_| ())
    };
    assert_eq!(machine(0x20_0000), Ok(()));
    assert_eq!(machine(0x20_0001), Err(OdoError::Misaligned));
    assert!(machine(0).is_err());
}

#[test]
fn a_guest_has_one_to_four_processors() {
    let machine = |processors| {
        let board = Board {
            processors,
            ..BOARD
        };
        Machine::new(&board, Capacity::default(), 0).map(|_| ())
    };
    for processors in 1..=4 {
        assert_eq!(machine(processors), Ok(()));
    }
    for processors in [0, 5, u32::MAX] {
        assert_eq!(machine(processors), Err(OdoError::InvalidRange));
    }
}
