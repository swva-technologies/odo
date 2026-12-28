// SPDX-License-Identifier: MIT
//! The bench itself: what the kernel does for a guest and its monitor, in the least code
//! that will do it.
//!
//! Each of a guest's processors runs on one of the machine's, where [`Processor::run`] is
//! its loop.  The monitor, the devices and what the processors tell each other are one
//! [`Guest`], and a processor takes that for as long as it needs the monitor.  So the monitor
//! does one thing at a time, as the server of a guest will on Odo.  Two guests run side by side
//! on processors of their own, and share only the `workplace`
//! and the switch in `network`.
//!
//! The RAM of QEMU's machine, 768 MiB from `0x40000000`, holds:
//!
//! | From | What |
//! |---|---|
//! | `0x40100000` | this program |
//! | `0x44000000` | the first guest's disk, and at 4 MiB the pictures it has the bench keep |
//! | `0x45000000` | those of the second |
//! | `0x46000000` | what is on the screen |
//! | `0x47fff000` | the lengths of the two files, and which runs they are for |
//! | `0x48000000` | the kernel's file |
//! | `0x4c000000` | the initial file system |
//! | `0x50000000` | the first guest's RAM |
//! | `0x60000000` | the second's |

#![allow(unsafe_code)]

use core::fmt::Write;
use core::panic::PanicInfo;

use odo_core_device_tree::{NETWORK_POOL, NETWORK_POOL_SIZE, POOL_SIZE, RAM_BASE, WINDOW_POOL};
use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_sha256::{digest, Digest};
use odo_core_system_register::IdRegister;
use odo_kernel_loader::Work;
use odo_monitor::start::{prepare, Images};
use odo_monitor::{
    Backends, Console, Devices, End, Exited, Interface, Machine, Offer, Particulars, Progress,
    Queue, Reply, Unclaimed, Virtio, INTERFACE_BASE, MOST_PROCESSORS, QUEUES,
};
use odo_types::{Ipa, LinkAddress, Untrusted, VcpuId};
use odo_untrusted::open;

use crate::desktop::{Desktop, SLOTS_SIZE};
use crate::disk::Disk;
use crate::hardware::{
    check_stack, clean, count, finish, give, hold, identification, mark_stack, memory, put, read,
    run, start_processor, stop, write, Exit, Host, Lock, Registers, Signal, Window, MOST_GUESTS,
};
use crate::interrupts;
use crate::network::{self, Network};
use crate::shown::{ADDRESSES, ALONE, BESIDE};
use crate::workplace::{Workplace, FRAME, WORKPLACE};

/// Where the first guest's storage is, and how far the second's is from it.  Its disk's content
/// comes first, and then its pictures.
const STORAGE: u64 = 0x4400_0000;
const STORAGE_SIZE: u64 = 0x100_0000;
const DISK_SIZE: u64 = 0x40_0000;
const _: () = assert!(DISK_SIZE + SLOTS_SIZE == STORAGE_SIZE);
/// Where the screen's content is.
const SCREEN: u64 = 0x4600_0000;
/// Where the lengths of the two files are, and a number in [`GUESTS`].
const FILES: u64 = 0x47ff_f000;
/// Where the kernel's file is.
const KERNEL: u64 = 0x4800_0000;
/// Where the initial file system is.
const INITRAMFS: u64 = 0x4c00_0000;
/// The most either file can be.
const LONGEST_FILE: u64 = 0x400_0000;
/// Where the first guest's RAM is, followed by the second's, and where each finds its own.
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

/// How much RAM a guest has.
const RAM_SIZE: u64 = 0x1000_0000;

/// The devices of Linux that runs beside another.  Alone, it has no network.  Its window's pool has room for four pictures that fill the screen.
const EVERY_DEVICE: Devices = Devices {
    disk: true,
    network: true,
    window: 0x100_0000,
    hears: true,
};
const NO_DEVICE: Devices = Devices {
    disk: false,
    network: false,
    window: 0,
    hears: false,
};

/// A guest in a run: how many processors it has, its devices, what it is told, what an access to
/// nothing does, and how it must end.
struct Plan {
    processors: u32,
    devices: Devices,
    command_line: &'static [u8],
    unclaimed: Unclaimed,
    end: End,
}

/// A run of `odo-bench-guest`.
const fn small(command_line: &'static [u8], unclaimed: Unclaimed, end: End) -> Plan {
    Plan {
        processors: 1,
        devices: NO_DEVICE,
        command_line,
        unclaimed,
        end,
    }
}

/// A run of Linux with `odo-bench-init`, with a network or without.
const fn linux(command_line: &'static [u8], processors: u32, network: bool, end: End) -> Plan {
    Plan {
        processors,
        devices: Devices {
            network,
            ..EVERY_DEVICE
        },
        command_line,
        unclaimed: Unclaimed::Abort,
        end,
    }
}

/// The guests that run at the same time.  The first has the machine's first processors, and the
/// second those after them.
type Run = &'static [Plan];

/// What to do with `odo-bench-guest`, with Linux alone, and with two of them side by side.
const RUNS: [&[Run]; 3] = [
    &[
        &[small(b"run=first", Unclaimed::Abort, End::Reset)],
        &[small(b"run=second", Unclaimed::Abort, End::Shutdown)],
        &[small(b"run=stopped", Unclaimed::Stop, End::Unclaimed)],
    ],
    &[
        &[linux(linux!("run=first"), 4, false, End::Reset)],
        &[linux(linux!("run=second"), 4, false, End::Shutdown)],
    ],
    &[&[
        linux(linux!("run=left"), 2, true, End::Shutdown),
        linux(linux!("run=right"), 2, true, End::Shutdown),
    ]],
];

/// How many processors a run takes.
fn processors(run: Run) -> u32 {
    run.iter().map(|plan| plan.processors).sum()
}

/// A guest that runs.
struct Guest {
    processors: u32,
    /// The machine's processor that is its first.
    first: u32,
    machine: Machine,
    served: Served,
    /// The system's count when it began.
    start: u64,
    /// Where each processor that was started, and has not begun, is to begin.
    starts: [Option<Start>; MOST_PROCESSORS],
    exits: u64,
    ended: Option<End>,
    printer: Printer,
}

/// What serves the guest's devices.
struct Served {
    disk: Disk,
    network: Network,
    desktop: Desktop,
}

impl Served {
    /// Does some of what waits.  Whether more may wait.
    fn serve(&mut self, machine: &mut Machine) -> bool {
        // Each has its turn, also when the other has more.
        self.disk.serve(machine) | self.network.serve(machine) | self.desktop.serve(machine)
    }
}

impl Backends for Served {
    fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; QUEUES]) {
        match (device, queues) {
            (Virtio::Disk, [Some(queue), _]) => self.disk.start(features, &queue),
            (Virtio::Disk, _) => {}
            (Virtio::Network, _) => self.network.start(features, queues),
            _ => self.desktop.start(device, features, queues),
        }
    }

    fn notify(&mut self, device: Virtio, _: usize) {
        match device {
            Virtio::Disk => self.disk.notify(),
            Virtio::Network => self.network.notify(),
            _ => self.desktop.notify(device),
        }
    }

    fn release(&mut self, device: Virtio) {
        match device {
            Virtio::Disk => self.disk.release(),
            Virtio::Network => self.network.release(),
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

/// The guests, during a run.
static GUESTS: [Lock<Option<Guest>>; MOST_GUESTS] = [const { Lock::new(None) }; MOST_GUESTS];
/// The run.
static RUN: Lock<Run> = Lock::new(&[]);
/// Raised when a run begins, and by each processor but the first when it is done with one.
static BEGUN: Signal = Signal::new();
static DONE: Signal = Signal::new();

/// A guest, during a run.
fn guest(number: usize) -> &'static Lock<Option<Guest>> {
    let guest = GUESTS.get(number);
    guest.unwrap_or_else(|| stop(format_args!("bench: no guest {number}")))
}

/// Where each of the machine's processors enters.
pub(crate) extern "C" fn bench_main(cpu: u32) -> ! {
    mark_stack(cpu);
    if cpu == 0 {
        first();
    }
    for run in 1.. {
        BEGUN.wait_for(run);
        let run = *RUN.take();
        take_part(run, cpu);
        DONE.raise();
    }
    stop(format_args!("bench: too many runs"))
}

/// Runs a guest on one of the machine's processors, if the run has one for it.
fn take_part(run: Run, cpu: u32) {
    let mut first = 0;
    for (guest, plan) in run.iter().enumerate() {
        if (first..first + plan.processors).contains(&cpu) {
            Processor::new(guest, cpu - first).run(processors(run) == 1);
        }
        first += plan.processors;
    }
    check_stack(cpu);
}

/// The files that QEMU put in memory for the guests, and their hashes, which the manifest would
/// have.
struct Files {
    kernel: &'static [u8],
    kernel_hash: Digest,
    initramfs: &'static [u8],
    initramfs_hash: Digest,
}

/// Runs the guests that QEMU put in memory, as one of [`RUNS`] says.
fn first() -> ! {
    // SAFETY: QEMU wrote the description, and nothing else is there.
    let files = unsafe { memory(FILES, 24) };
    let (words, _) = files.as_chunks::<8>();
    let [kernel, initramfs, wanted] = words else {
        stop(format_args!("bench: no description of the files"));
    };
    let runs = usize::try_from(u64::from_le_bytes(*wanted))
        .ok()
        .and_then(|number| RUNS.get(number))
        .unwrap_or_else(|| stop(format_args!("bench: no such runs")));
    let [kernel, initramfs] = [(KERNEL, kernel), (INITRAMFS, initramfs)].map(|(at, length)| {
        let length = u64::from_le_bytes(*length);
        if length > LONGEST_FILE {
            stop(format_args!("bench: a file of {length} bytes"));
        }
        // SAFETY: QEMU wrote the file, and nothing else is there.
        let file = unsafe { memory(at, length) };
        &*file
    });
    let files = Files {
        kernel,
        kernel_hash: hash_of(kernel),
        initramfs,
        initramfs_hash: hash_of(initramfs),
    };
    let mut work = Work::new();
    let mut every_served = [0, 1].map(|guest| Some(served(guest)));
    let most = runs.iter().map(|run| processors(run)).max().unwrap_or(0);
    (1..most).for_each(start_processor);
    // A machine that restarts keeps its disk.  The first run has new machines.
    let mut restarted = false;
    for (n, &run) in (1..).zip(*runs) {
        // SAFETY: nothing else is there.
        let frame = unsafe { Window::new(SCREEN, FRAME) };
        let mut firsts = [0; MOST_GUESTS];
        let mut first = 0;
        for (place, plan) in firsts.iter_mut().zip(run) {
            *place = first;
            first += plan.processors;
        }
        let firsts = firsts.get(..run.len()).unwrap_or_default();
        let has_windows = run.iter().all(|plan| plan.devices.window != 0);
        network::begin(firsts);
        *WORKPLACE.take() = has_windows.then(|| Workplace::new(frame, firsts));
        for (number, (plan, first)) in run.iter().zip(firsts).enumerate() {
            let served = every_served.get_mut(number).and_then(Option::take);
            let Some(mut served) = served else {
                stop(format_args!("bench: nothing serves guest {number}"));
            };
            if !restarted {
                served.disk.renew();
            }
            let beside = (run.len() > 1).then_some(number);
            let begun = begin(plan, number, *first, beside, served, &files, &mut work);
            *guest(number).take() = Some(begun);
        }
        *RUN.take() = run;
        BEGUN.raise();
        take_part(run, 0);
        DONE.wait_for(n * u64::from(most - 1));
        for ((number, plan), served) in run.iter().enumerate().zip(&mut every_served) {
            let Some(mut guest) = guest(number).take().take() else {
                stop(format_args!("bench: no guest"));
            };
            guest.printer.end_line();
            *served = Some(guest.served);
            let _ = match guest.ended {
                Some(ended) => writeln!(Host, "bench: {ended:?} after {} exits", guest.exits),
                None => Ok(()),
            };
            if guest.ended != Some(plan.end) {
                stop(format_args!("bench: expected {:?}", plan.end));
            }
            restarted = plan.end == End::Reset;
        }
        if let Some(workplace) = WORKPLACE.take().take() {
            if !workplace.has_seen_all() {
                stop(format_args!(
                    "bench: a guest's window did not show both pictures"
                ));
            }
            let _ = writeln!(Host, "bench: every guest's window showed both pictures");
        }
    }
    let _ = writeln!(Host, "bench: every run ended as it should");
    finish(0)
}

/// Puts guest `number` in its RAM, with processors from `first` on, before it runs.  `beside` is
/// its number too if it does not run alone.
fn begin(
    plan: &Plan,
    number: usize,
    first: u32,
    beside: Option<usize>,
    mut served: Served,
    files: &Files,
    work: &mut Work,
) -> Guest {
    let &Plan {
        processors,
        devices,
        command_line,
        unclaimed,
        ..
    } = plan;
    let images = Images {
        kernel: files.kernel,
        kernel_hash: &files.kernel_hash,
        initramfs: files.initramfs,
        initramfs_hash: &files.initramfs_hash,
        command_line,
        processors: processors.into(),
        console: true,
        devices,
    };
    let at = RAM + crate::hardware::number(number) * RAM_SIZE;
    let begin = {
        // SAFETY: nothing else is there, and the guest does not run now.
        let ram = unsafe { memory(at, RAM_SIZE) };
        ram.fill(0);
        let begin = prepare(&images, ram, work)
            .unwrap_or_else(|why| stop(format_args!("bench: not started: {why:?}")));
        clean(ram);
        begin
    };
    give(
        number,
        GUEST_RAM,
        at,
        RAM_SIZE,
        INTERFACE_BASE.raw(),
        interrupts::VIRTUAL_CPU,
    );
    // What the last run left in the queues, or on the screen, is not this one's.
    served.disk.release();
    served.network.release();
    let drawing = beside.and_then(|number| BESIDE.get(number));
    served.desktop.clear(*drawing.unwrap_or(&ALONE));
    let start = count();
    let address = ADDRESSES.get(number).copied().unwrap_or_default();
    let particulars = Particulars {
        sectors: served.disk.capacity(),
        address: LinkAddress::new(address),
    };
    let machine = Machine::new(
        RAM_SIZE,
        processors,
        true,
        devices,
        particulars,
        unclaimed,
        start,
    )
    .unwrap_or_else(|why| stop(format_args!("bench: no machine: {why:?}")));
    let mut starts = [None; MOST_PROCESSORS];
    let [begins, ..] = &mut starts;
    *begins = Some(Start {
        entry: begin.entry.raw(),
        context: begin.tree.raw(),
    });
    Guest {
        processors,
        first,
        machine,
        served,
        start,
        starts,
        exits: 0,
        ended: None,
        printer: Printer::new(beside),
    }
}

/// What serves a guest's devices, before the first run.  To be called once for each.
fn served(guest: usize) -> Served {
    let guest_number = crate::hardware::number(guest);
    let storage = STORAGE + guest_number * STORAGE_SIZE;
    let ram = RAM + guest_number * RAM_SIZE;
    // SAFETY: nothing else is there.
    let content = unsafe { memory(storage, DISK_SIZE) };
    // SAFETY: the disk's pool is the start of the guest's RAM, which this program has a reference
    // to only before a run.  The devices are served and asked only during one.
    let disk_pool = unsafe { Window::new(ram, POOL_SIZE) };
    let [network_pool, window_pool] =
        [NETWORK_POOL, WINDOW_POOL].map(|pool| ram + (pool.raw() - RAM_BASE.raw()));
    // SAFETY: the network device's pool is in the guest's RAM too, after the disk's.
    let network_pool = unsafe { Window::new(network_pool, NETWORK_POOL_SIZE) };
    // SAFETY: and the window's is after that.
    let window_pool = unsafe { Window::new(window_pool, EVERY_DEVICE.window) };
    // SAFETY: nothing else is there.
    let slots = unsafe { Window::new(storage + DISK_SIZE, SLOTS_SIZE) };
    Served {
        disk: Disk::new(content, disk_pool),
        network: Network::new(guest, network_pool),
        desktop: Desktop::new(guest, slots, window_pool),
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

/// One of a guest's processors, on one of the machine's.
struct Processor {
    guest: usize,
    /// Its number in the guest.
    number: u32,
    doing: Doing,
    registers: Registers,
    /// Whether its virtual timer held its line up when the turn was last settled.
    timer: bool,
}

impl Processor {
    /// One that is off.
    fn new(guest: usize, number: u32) -> Self {
        Self {
            guest,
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
            if let Some(guest) = guest(self.guest).take().as_mut() {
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
        let mut taken = guest(self.guest).take();
        let Some(guest) = taken.as_mut().filter(|guest| guest.ended.is_none()) else {
            return false;
        };
        let id = VcpuId::new(self.number);
        if let Some(Start { entry, context }) =
            guest.starts.get_mut(index(id)).and_then(Option::take)
        {
            hold(self.guest, self.number, guest.start);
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
            interrupts::call(guest.first + self.number);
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
                interrupts::call(guest.first + other);
            }
        }
    }

    /// Has the monitor answer an exit, and does what it says.
    fn answer(&mut self, guest: &mut Guest) {
        let id = VcpuId::new(self.number);
        match guest
            .machine
            .answer(id, self, &mut guest.printer, &mut guest.served)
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

/// Prints what a guest prints, a line at a time, so that two guests' lines do not mix.
struct Printer {
    /// Its number, if there is another.
    guest: Option<usize>,
    line: [u8; 256],
    length: usize,
}

/// Taken by whoever prints a guest's line.
static PRINTS: Lock<()> = Lock::new(());

impl Printer {
    const fn new(guest: Option<usize>) -> Self {
        Self {
            guest,
            line: [0; 256],
            length: 0,
        }
    }

    /// Prints what there is of a line.
    fn end_line(&mut self) {
        let length = core::mem::take(&mut self.length);
        if length == 0 {
            return;
        }
        let _taken = PRINTS.take();
        if let Some(guest) = self.guest {
            let _ = Host.write_fmt(format_args!("{}| ", guest + 1));
        }
        self.line.iter().take(length).copied().for_each(put);
    }
}

impl Console for Printer {
    fn print(&mut self, byte: u8) {
        if let Some(place) = self.line.get_mut(self.length) {
            *place = byte;
            self.length += 1;
        }
        if byte == b'\n' || self.length == self.line.len() {
            self.end_line();
        }
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    stop(format_args!("bench: {info}"))
}
