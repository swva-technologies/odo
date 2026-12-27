// SPDX-License-Identifier: MIT
//! The bench itself: what the kernel does for a guest and its monitor, in the least code
//! that will do it.
//!
//! Each of the guest's processors runs on one of the machine's, where [`Processor::run`] is
//! its loop.  The monitor, the devices and what the processors tell each other are one
//! [`Guest`], and a processor takes that for as long as it needs the monitor.  So the monitor
//! does one thing at a time, as the server of a guest will on Odo.
//!
//! The RAM of QEMU's machine, 512 MiB from `0x40000000`, holds:
//!
//! | From | What |
//! |---|---|
//! | `0x40100000` | this program |
//! | `0x46000000` | the guest's disk |
//! | `0x46400000` | the pictures that the guest has the bench keep |
//! | `0x47fff000` | the lengths of the two files, and which guest they are |
//! | `0x48000000` | the kernel's file |
//! | `0x4c000000` | the initial file system |
//! | `0x50000000` | the guest's RAM |

#![allow(unsafe_code)]

use core::fmt::Write;
use core::panic::PanicInfo;

use odo_core_device_tree::{POOL_SIZE, RAM_BASE, WINDOW_POOL};
use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_sha256::{digest, Digest};
use odo_core_system_register::IdRegister;
use odo_kernel_loader::Work;
use odo_monitor::start::{prepare, Images};
use odo_monitor::{
    Backends, Console, Devices, End, Exited, Interface, Machine, Offer, Progress, Queue, Reply,
    Unclaimed, Virtio, INTERFACE_BASE, MOST_PROCESSORS, QUEUES,
};
use odo_types::{Ipa, Untrusted, VcpuId};
use odo_untrusted::open;

use crate::desktop::{Desktop, SLOTS_SIZE};
use crate::disk::{first_word, Disk};
use crate::hardware::{
    clean, count, finish, give, hold, identification, memory, put, read, run, start_processor,
    stop, write, Exit, Host, Lock, Registers, Signal, Window,
};
use crate::interrupts;

/// Where the disk's content is, and how long it is.
const DISK: u64 = 0x4600_0000;
const DISK_SIZE: u64 = 0x40_0000;
/// Where the guest's pictures are.
const SLOTS: u64 = 0x4640_0000;
/// Where the lengths of the two files are, and a number in [`GUESTS`].
const FILES: u64 = 0x47ff_f000;
/// Where the kernel's file is.
const KERNEL: u64 = 0x4800_0000;
/// Where the initial file system is.
const INITRAMFS: u64 = 0x4c00_0000;
/// The most either file can be.
const LONGEST_FILE: u64 = 0x400_0000;
/// Where the guest's RAM is, and where the guest finds it.
const RAM: u64 = 0x5000_0000;
const GUEST_RAM: u64 = 0x4000_0000;
/// Linux is told to show its log on the development console, as early as it can and to the
/// end, and to end the machine if it panics.
macro_rules! linux {
    ($run:literal) => {
        concat!(
            "earlycon=pl011,0x9000000 keep_bootcon loglevel=8 printk.devkmsg=on panic=-1 ",
            $run
        )
        .as_bytes()
    };
}

/// How much RAM the guest has.
const RAM_SIZE: u64 = 0x1000_0000;

/// How many processors a guest has, its devices, and its runs.
type Kind = (u32, Devices, &'static [Run]);

/// The devices of Linux.  Its window's pool has room for four pictures that fill the screen.
const EVERY_DEVICE: Devices = Devices {
    disk: true,
    window: 0x100_0000,
    hears: true,
};
const NO_DEVICE: Devices = Devices {
    disk: false,
    window: 0,
    hears: false,
};

/// What a guest is told, what an access to nothing does, and how the guest must end.
type Run = (&'static [u8], Unclaimed, End);

/// The runs of each guest: `odo-bench-guest`, and Linux with `odo-bench-init`.
const GUESTS: [Kind; 2] = [
    (
        1,
        NO_DEVICE,
        &[
            (b"run=first", Unclaimed::Abort, End::Reset),
            (b"run=second", Unclaimed::Abort, End::Shutdown),
            (b"run=stopped", Unclaimed::Stop, End::Unclaimed),
        ],
    ),
    (
        4,
        EVERY_DEVICE,
        &[
            (linux!("run=first"), Unclaimed::Abort, End::Reset),
            (linux!("run=second"), Unclaimed::Abort, End::Shutdown),
        ],
    ),
];

/// A guest that runs.
struct Guest {
    processors: u32,
    machine: Machine,
    served: Served,
    /// The system's count when it began.
    start: u64,
    /// Where each processor that was started, and has not begun, is to begin.
    starts: [Option<Start>; MOST_PROCESSORS],
    exits: u64,
    ended: Option<End>,
}

/// What serves the guest's devices.
struct Served {
    disk: Disk,
    desktop: Desktop,
}

impl Served {
    /// Does some of what waits.  Whether more may wait.
    fn serve(&mut self, machine: &mut Machine) -> bool {
        // Each has its turn, also when the other has more.
        self.disk.serve(machine) | self.desktop.serve(machine)
    }
}

impl Backends for Served {
    fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; QUEUES]) {
        match (device, queues) {
            (Virtio::Disk, [Some(queue), _]) => self.disk.start(features, &queue),
            (Virtio::Disk, _) => {}
            _ => self.desktop.start(device, features, queues),
        }
    }

    fn notify(&mut self, device: Virtio, _: usize) {
        match device {
            Virtio::Disk => self.disk.notify(),
            _ => self.desktop.notify(device),
        }
    }

    fn release(&mut self, device: Virtio) {
        match device {
            Virtio::Disk => self.disk.release(),
            _ => self.desktop.release(device),
        }
    }
}

/// Where a processor begins: its program counter and its `X0`.
#[derive(Clone, Copy)]
struct Start {
    entry: u64,
    context: u64,
}

/// The guest, during a run.
static GUEST: Lock<Option<Guest>> = Lock::new(None);
/// Raised when a run begins, and by each processor but the first when it is done with one.
static BEGUN: Signal = Signal::new();
static DONE: Signal = Signal::new();

/// Where each of the machine's processors enters.
pub(crate) extern "C" fn bench_main(cpu: u32) -> ! {
    if cpu == 0 {
        first();
    }
    for run in 1.. {
        BEGUN.wait_for(run);
        Processor::new(cpu).run(false);
        DONE.raise();
    }
    stop(format_args!("bench: too many runs"))
}

/// Runs the guest that QEMU put in memory once for each of its [`GUESTS`] runs.
fn first() -> ! {
    // SAFETY: QEMU wrote the description, and nothing else is there.
    let files = unsafe { memory(FILES, 24) };
    let (words, _) = files.as_chunks::<8>();
    let [kernel, initramfs, guest_number] = words else {
        stop(format_args!("bench: no description of the files"));
    };
    let &(processors, devices, runs) = usize::try_from(u64::from_le_bytes(*guest_number))
        .ok()
        .and_then(|number| GUESTS.get(number))
        .unwrap_or_else(|| stop(format_args!("bench: no such guest")));
    let [kernel, initramfs] = [(KERNEL, kernel), (INITRAMFS, initramfs)].map(|(at, length)| {
        let length = u64::from_le_bytes(*length);
        if length > LONGEST_FILE {
            stop(format_args!("bench: a file of {length} bytes"));
        }
        // SAFETY: QEMU wrote the file, and nothing else is there.
        let file = unsafe { memory(at, length) };
        &*file
    });
    // The manifest would have these.
    let [kernel_hash, initramfs_hash] = [kernel, initramfs].map(hash_of);
    let mut work = Work::new();
    // The disk outlives the guest's runs, as a disk does.
    let mut served = served();
    (1..processors).for_each(start_processor);
    for (run, &(command_line, unclaimed, end)) in (1..).zip(runs) {
        let images = Images {
            kernel,
            kernel_hash: &kernel_hash,
            initramfs,
            initramfs_hash: &initramfs_hash,
            command_line,
            processors: processors.into(),
            console: true,
            devices,
        };
        let begin = {
            // SAFETY: nothing else is there, and the guest does not run now.
            let ram = unsafe { memory(RAM, RAM_SIZE) };
            ram.fill(0);
            let begin = prepare(&images, ram, &mut work)
                .unwrap_or_else(|why| stop(format_args!("bench: not started: {why:?}")));
            clean(ram);
            begin
        };
        give(
            GUEST_RAM,
            RAM,
            RAM_SIZE,
            INTERFACE_BASE.raw(),
            interrupts::VIRTUAL_CPU,
        );
        // What the last run left in the queues, or on the screen, is not this one's.
        served.disk.release();
        served.desktop.clear();
        let start = count();
        let sectors = served.disk.capacity();
        let machine = Machine::new(
            RAM_SIZE, processors, true, devices, sectors, unclaimed, start,
        )
        .unwrap_or_else(|why| stop(format_args!("bench: no machine: {why:?}")));
        let mut starts = [None; MOST_PROCESSORS];
        let [first, ..] = &mut starts;
        *first = Some(Start {
            entry: begin.entry.raw(),
            context: begin.tree.raw(),
        });
        *GUEST.take() = Some(Guest {
            processors,
            machine,
            served,
            start,
            starts,
            exits: 0,
            ended: None,
        });
        BEGUN.raise();
        Processor::new(0).run(processors == 1);
        DONE.wait_for(run * u64::from(processors - 1));
        let Some(guest) = GUEST.take().take() else {
            stop(format_args!("bench: no guest"));
        };
        served = guest.served;
        let _ = match guest.ended {
            Some(ended) => writeln!(Host, "bench: {ended:?} after {} exits", guest.exits),
            None => Ok(()),
        };
        if guest.ended != Some(end) {
            stop(format_args!("bench: expected {end:?}"));
        }
        if devices.window != 0 {
            if !served.desktop.has_seen_all() {
                stop(format_args!(
                    "bench: the guest's screen did not show both pictures"
                ));
            }
            let _ = writeln!(Host, "bench: the guest's screen showed both pictures");
        }
    }
    let _ = writeln!(Host, "bench: every run ended as it should");
    finish(0)
}

/// What serves the guest's devices, before its first run.  To be called once.
fn served() -> Served {
    // SAFETY: nothing else is there.
    let content = unsafe { memory(DISK, DISK_SIZE) };
    for (n, word) in (0..).zip(content.as_chunks_mut().0) {
        *word = first_word(n).to_le_bytes();
    }
    // SAFETY: the disk's pool is the start of the guest's RAM, which this program has a reference
    // to only before a run.  The devices are served and asked only during one.
    let disk_pool = unsafe { Window::new(RAM, POOL_SIZE) };
    let window_pool = RAM + (WINDOW_POOL.raw() - RAM_BASE.raw());
    // SAFETY: the window's pool is in the guest's RAM too, after the disk's.
    let window_pool = unsafe { Window::new(window_pool, EVERY_DEVICE.window) };
    // SAFETY: nothing else is there.
    let slots = unsafe { memory(SLOTS, SLOTS_SIZE) };
    Served {
        disk: Disk::new(content, disk_pool),
        desktop: Desktop::new(slots, window_pool),
    }
}

/// A file's hash.
fn hash_of(file: &[u8]) -> Digest {
    digest(file).unwrap_or_else(|| stop(format_args!("bench: a file too long to hash")))
}

/// What a processor of the guest does.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Doing {
    /// It runs.
    Running,
    /// It executed `WFI`, and waits for an interrupt.
    Waiting,
    /// It made the power call that waits for one.
    Suspended,
    /// It is off.
    Off,
}

/// A processor's place in an array.
fn index(processor: VcpuId) -> usize {
    usize::try_from(processor.raw()).unwrap_or(usize::MAX)
}

/// Moves the guest past an instruction that was done for it.
fn advance(bytes: u8) {
    write!("elr_el2", read!("elr_el2") + u64::from(bytes));
}

/// One of the guest's processors, on the machine's processor of the same number.
struct Processor {
    number: u32,
    doing: Doing,
    registers: Registers,
    /// Whether its virtual timer held its line up when the turn was last settled.
    timer: bool,
}

impl Processor {
    /// One that is off.
    fn new(number: u32) -> Self {
        Self {
            number,
            doing: Doing::Off,
            registers: [0; 31],
            timer: false,
        }
    }

    /// Runs the guest on this processor until the guest ends.  `alone` says that it has no
    /// other processor.
    fn run(mut self, alone: bool) {
        // The last run may have left it on.
        write!("cntv_ctl_el0", 0);
        interrupts::begin();
        while self.settle() {
            if self.doing != Doing::Running {
                if !interrupts::wait_for_end_of_turn(alone) {
                    stop(format_args!("bench: the guest waits for nothing"));
                }
                continue;
            }
            match run(&mut self.registers) {
                Exit::Synchronous => {}
                Exit::Interrupt => continue,
                Exit::Other(vector) => {
                    stop(format_args!("bench: the guest left by vector {vector}"));
                }
            }
            // `WFI` is the kernel's.
            if read!("esr_el2") >> 26 == 0x01 {
                advance(4);
                self.doing = Doing::Waiting;
            }
            if let Some(guest) = GUEST.take().as_mut() {
                guest.exits += 1;
                if self.doing == Doing::Running {
                    self.answer(guest);
                }
            }
        }
    }

    /// What comes before this processor runs or waits: it begins if it was started, the devices
    /// are served, and the monitor says which interrupts it and the others are to have.  Whether the
    /// guest goes on.
    fn settle(&mut self) -> bool {
        // Whoever calls after this may have changed something that this does not see.
        interrupts::heard();
        let mut taken = GUEST.take();
        let Some(guest) = taken.as_mut().filter(|guest| guest.ended.is_none()) else {
            return false;
        };
        let id = VcpuId::new(self.number);
        if let Some(Start { entry, context }) =
            guest.starts.get_mut(index(id)).and_then(Option::take)
        {
            hold(self.number, guest.start);
            interrupts::restart();
            self.registers = [0; 31];
            self.registers[0] = context;
            write!("elr_el2", entry);
            // EL1 with its own stack pointer, and every interrupt masked.
            write!("spsr_el2", 0x3c5);
            guest.machine.arrived(id);
            self.doing = Doing::Running;
        }
        if guest.served.serve(&mut guest.machine) {
            interrupts::call(self.number);
        }
        let now = count();
        // Read once: were it read again for the end of the turn, a timer that fires in
        // between would be neither offered to the guest nor able to end its turn.
        self.timer = interrupts::virtual_timer();
        let delay = guest
            .machine
            .settle(id, now, self)
            .unwrap_or_else(|why| stop(format_args!("bench: not settled: {why:?}")));
        self.call_others(guest, |guest, other| {
            guest.starts.get(index(other)).is_some_and(Option::is_some)
                || guest.machine.is_due(other)
        });
        interrupts::turn_ends_at(delay.map(|ticks| now.saturating_add(ticks)), self.timer);
        if matches!(self.doing, Doing::Waiting | Doing::Suspended) && interrupts::offered() {
            if self.doing == Doing::Suspended {
                self.registers[0] = 0;
                guest.machine.woken(id);
            }
            self.doing = Doing::Running;
        }
        true
    }

    /// Ends the turns of those of the guest's other processors that something waits for.
    fn call_others(&self, guest: &Guest, waits: impl Fn(&Guest, VcpuId) -> bool) {
        for other in (0..guest.processors).filter(|other| *other != self.number) {
            if waits(guest, VcpuId::new(other)) {
                interrupts::call(other);
            }
        }
    }

    /// Has the monitor answer an exit, and does what it says.
    fn answer(&mut self, guest: &mut Guest) {
        let id = VcpuId::new(self.number);
        match guest
            .machine
            .answer(id, self, &mut Printer, &mut guest.served)
        {
            Reply::Resume { value, advance: by } => {
                if let (Some(value), Some(register)) = (value, self.named()) {
                    *register = value;
                }
                advance(by);
            }
            Reply::Return(value) => self.registers[0] = value,
            Reply::Hold => self.doing = Doing::Suspended,
            Reply::Start {
                processor,
                entry,
                context,
            } => {
                let Some(start) = guest.starts.get_mut(index(processor)) else {
                    stop(format_args!("bench: no processor {processor:?}"));
                };
                *start = Some(Start {
                    entry: entry.raw(),
                    context: open(context),
                });
                self.registers[0] = 0;
            }
            Reply::Stop => {
                write!("cntv_ctl_el0", 0);
                self.doing = Doing::Off;
            }
            Reply::Enter(entry) => {
                write!("elr_el2", open(entry.pc));
                write!("spsr_el2", open(entry.status));
                write!("elr_el1", open(entry.elr));
                write!("spsr_el1", open(entry.spsr));
                write!("esr_el1", open(entry.esr));
                if let Some(far) = entry.far {
                    write!("far_el1", open(far));
                }
            }
            Reply::End(end) => {
                guest.ended = Some(end);
                self.call_others(guest, |_, _| true);
            }
        }
    }

    /// The number of the general-purpose register that the exit's syndrome names.  31 is the
    /// zero register.
    fn number() -> usize {
        let syndrome = read!("esr_el2");
        let register = match syndrome >> 26 {
            0x24 => (syndrome >> 16) & 0x1f,
            0x18 => (syndrome >> 5) & 0x1f,
            _ => 31,
        };
        usize::try_from(register).unwrap_or(31)
    }

    /// That register, unless it is the zero register.
    fn named(&mut self) -> Option<&mut u64> {
        self.registers.get_mut(Self::number())
    }
}

impl Interface for Processor {
    fn progress(&self, interrupt: u32) -> Progress {
        interrupts::progress(interrupt)
    }

    fn offer(&mut self, offer: Offer) {
        if !interrupts::offer(offer) {
            stop(format_args!("bench: no list register for {offer:?}"));
        }
    }

    fn take_back(&mut self, interrupt: u32) {
        interrupts::take_back(interrupt);
    }

    fn virtual_timer(&self) -> bool {
        self.timer
    }
}

impl Exited for Processor {
    fn syndrome(&self) -> Untrusted<u64> {
        Untrusted::new(read!("esr_el2"))
    }

    fn accessed(&self) -> Untrusted<Ipa> {
        let page = (read!("hpfar_el2") & 0xfff_ffff_fff0) << 8;
        Untrusted::new(Ipa::new(page | (read!("far_el2") & 0xfff)))
    }

    fn operand(&self) -> Untrusted<u64> {
        Untrusted::new(self.registers.get(Self::number()).copied().unwrap_or(0))
    }

    fn call(&self) -> Call {
        let [x0, x1, x2, x3, ..] = self.registers.map(Untrusted::new);
        Call { x0, x1, x2, x3 }
    }

    fn interrupted(&self) -> Interrupted {
        Interrupted {
            pc: Untrusted::new(read!("elr_el2")),
            status: Untrusted::new(read!("spsr_el2")),
            syndrome: self.syndrome(),
            address: Untrusted::new(read!("far_el2")),
            vector_table: Untrusted::new(read!("vbar_el1")),
            control: Untrusted::new(read!("sctlr_el1")),
        }
    }

    fn identification(&self, register: IdRegister) -> u64 {
        identification(register.crm(), register.op2())
    }

    fn count(&self) -> u64 {
        count()
    }
}

/// Prints what the guest prints.
struct Printer;

impl Console for Printer {
    fn print(&mut self, byte: u8) {
        put(byte);
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    stop(format_args!("bench: {info}"))
}
