// SPDX-License-Identifier: MIT
//! The bench itself: what the kernel does for a guest and its monitor, in the least code
//! that will do it.
//!
//! The RAM of QEMU's machine, 512 MiB from `0x40000000`, holds:
//!
//! | From | What |
//! |---|---|
//! | `0x40100000` | this program |
//! | `0x46000000` | the guest's disk |
//! | `0x47fff000` | the lengths of the two files, and which guest they are |
//! | `0x48000000` | the kernel's file |
//! | `0x4c000000` | the initial file system |
//! | `0x50000000` | the guest's RAM |

#![allow(unsafe_code)]

use core::fmt::Write;
use core::panic::PanicInfo;

use odo_core_device_tree::POOL_SIZE;
use odo_core_exception::Interrupted;
use odo_core_power::Call;
use odo_core_sha256::{digest, Digest};
use odo_core_system_register::IdRegister;
use odo_kernel_loader::Work;
use odo_monitor::start::{prepare, Images};
use odo_monitor::{
    Console, End, Exited, Interface, Machine, Offer, Progress, Reply, Unclaimed, INTERFACE_BASE,
};
use odo_types::{Ipa, Untrusted};
use odo_untrusted::open;

use crate::disk::{first_word, Disk};
use crate::hardware::{
    clean, count, finish, hold, identification, memory, put, read, run, stop, write, Exit, Host,
    Registers, Window,
};
use crate::interrupts;

/// Where the disk's content is, and how long it is.
const DISK: u64 = 0x4600_0000;
const DISK_SIZE: u64 = 0x40_0000;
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

/// Whether a guest has a disk, and its runs.
type Guest = (bool, &'static [Run]);

/// What a guest is told, what an access to nothing does, and how the guest must end.
type Run = (&'static [u8], Unclaimed, End);

/// The runs of each guest: `odo-bench-guest`, and Linux with `odo-bench-init`.
const GUESTS: [Guest; 2] = [
    (
        false,
        &[
            (b"run=first", Unclaimed::Abort, End::Reset),
            (b"run=second", Unclaimed::Abort, End::Shutdown),
            (b"run=stopped", Unclaimed::Stop, End::Unclaimed),
        ],
    ),
    (
        true,
        &[
            (linux!("run=first"), Unclaimed::Abort, End::Reset),
            (linux!("run=second"), Unclaimed::Abort, End::Shutdown),
        ],
    ),
];

/// Runs the guest that QEMU put in memory once for each of its [`GUESTS`] runs.
pub(crate) extern "C" fn bench_main() -> ! {
    // SAFETY: QEMU wrote the description, and nothing else is there.
    let files = unsafe { memory(FILES, 24) };
    let (words, _) = files.as_chunks::<8>();
    let [kernel, initramfs, guest_number] = words else {
        stop(format_args!("bench: no description of the files"));
    };
    let (has_disk, runs) = usize::try_from(u64::from_le_bytes(*guest_number))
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
    // SAFETY: nothing else is there.
    let content = unsafe { memory(DISK, DISK_SIZE) };
    for (n, word) in (0..).zip(content.as_chunks_mut().0) {
        *word = first_word(n).to_le_bytes();
    }
    // It outlives the guest's runs, as a disk does.
    // SAFETY: the pool is the start of the guest's RAM.  The disk is served and asked only while
    // the guest does not run, and nothing borrows its RAM then.
    let mut disk = Disk::new(content, unsafe { Window::new(RAM, POOL_SIZE) });
    for &(command_line, unclaimed, end) in *runs {
        let images = Images {
            kernel,
            kernel_hash: &kernel_hash,
            initramfs,
            initramfs_hash: &initramfs_hash,
            command_line,
            console: true,
            disk: *has_disk,
        };
        let (ended, exits) = guest(&images, unclaimed, &mut disk, &mut work);
        let _ = writeln!(Host, "bench: {ended:?} after {exits} exits");
        if ended != end {
            stop(format_args!("bench: expected {end:?}"));
        }
    }
    let _ = writeln!(Host, "bench: every run ended as it should");
    finish(0)
}

/// A file's hash.
fn hash_of(file: &[u8]) -> Digest {
    digest(file).unwrap_or_else(|| stop(format_args!("bench: a file too long to hash")))
}

/// Starts the guest, and gives why and after how many exits it ended.
fn guest(
    images: &Images<'_>,
    unclaimed: Unclaimed,
    disk: &mut Disk,
    work: &mut Work,
) -> (End, u64) {
    let begin = {
        // SAFETY: nothing else is there, and the guest does not run now.
        let ram = unsafe { memory(RAM, RAM_SIZE) };
        ram.fill(0);
        let begin = prepare(images, ram, work)
            .unwrap_or_else(|why| stop(format_args!("bench: not started: {why:?}")));
        clean(ram);
        begin
    };
    hold(
        GUEST_RAM,
        RAM,
        RAM_SIZE,
        INTERFACE_BASE.raw(),
        interrupts::VIRTUAL_CPU,
    );
    interrupts::begin();
    // What the last run left in the queue is not this one's.
    odo_monitor::Disk::release(disk);
    let capacity = images.disk.then(|| disk.capacity());
    let mut machine = Machine::new(RAM_SIZE, true, capacity, unclaimed, read!("cntvoff_el2"))
        .unwrap_or_else(|why| stop(format_args!("bench: no machine: {why:?}")));
    let mut processor = Processor {
        registers: [0; 31],
        timer: false,
    };
    processor.registers[0] = begin.tree.raw();
    write!("elr_el2", begin.entry.raw());
    // EL1 with its own stack pointer, and every interrupt masked.
    write!("spsr_el2", 0x3c5);
    let mut exits = 0;
    let mut waiting = Waiting::No;
    loop {
        disk.serve(&mut machine);
        let now = count();
        // Read once: were it read again for the end of the turn, a timer that fires in
        // between would be neither offered to the guest nor able to end its turn.
        processor.timer = interrupts::virtual_timer();
        let delay = machine
            .settle(now, &mut processor)
            .unwrap_or_else(|why| stop(format_args!("bench: not settled: {why:?}")));
        interrupts::turn_ends_at(
            delay.map(|ticks| now.saturating_add(ticks)),
            processor.timer,
        );
        if waiting != Waiting::No && !interrupts::offered() {
            if !interrupts::wait_for_end_of_turn() {
                stop(format_args!("bench: the guest waits for nothing"));
            }
            continue;
        }
        if waiting == Waiting::InCall {
            processor.registers[0] = 0;
            machine.woken();
        }
        waiting = Waiting::No;
        match run(&mut processor.registers) {
            Exit::Synchronous => {}
            Exit::Interrupt => continue,
            Exit::Other(vector) => {
                stop(format_args!("bench: the guest left by vector {vector}"));
            }
        }
        exits += 1;
        // `WFI` is the kernel's.
        if read!("esr_el2") >> 26 == 0x01 {
            advance(4);
            waiting = Waiting::AtInstruction;
            continue;
        }
        match machine.answer(&processor, &mut Printer, disk) {
            Reply::Resume { value, advance: by } => {
                if let (Some(value), Some(register)) = (value, processor.named()) {
                    *register = value;
                }
                advance(by);
            }
            Reply::Return(value) => processor.registers[0] = value,
            Reply::Hold => waiting = Waiting::InCall,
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
            Reply::End(end) => return (end, exits),
        }
    }
}

/// Whether the guest waits for an interrupt.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Waiting {
    /// It runs.
    No,
    /// It executed `WFI`.
    AtInstruction,
    /// It made the power call.
    InCall,
}

/// Moves the guest past an instruction that was done for it.
fn advance(bytes: u8) {
    write!("elr_el2", read!("elr_el2") + u64::from(bytes));
}

/// The guest's processor.
struct Processor {
    registers: Registers,
    /// Whether its virtual timer held its line up when the turn was last settled.
    timer: bool,
}

impl Processor {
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
