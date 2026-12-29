// SPDX-License-Identifier: MIT
//! The bench itself: what the kernel does for a guest and its monitor, in the least code
//! that will do it.
//!
//! Each of a guest's processors runs on one of the machine's, where [`Processor::run`] is
//! its loop.  The monitor, the devices and what the processors tell each other are one
//! [`Guest`], and a processor takes that for as long as it needs the monitor.  So the monitor
//! does one thing at a time, as the server of a guest will on Odo.  Two guests run side by side
//! on processors of their own, and share only the `workplace`, the switch in `network` and the
//! relay in `sockets`.
//!
//! What becomes of a guest is a [`Lifecycle`]'s to say.  The bench has each guest held for a while
//! now and then, as a manager may, and starts one again that ended if its manifest wants that,
//! while the other runs on.
//!
//! The RAM of QEMU's machine, 768 MiB from `0x40000000`, holds:
//!
//! | From | What |
//! |---|---|
//! | `0x40100000` | this program |
//! | `0x43e00000` | the disk, of which each guest has parts, unless it is a file on the host |
//! | `0x44800000` | by the manifest, the pictures of the first guest's window |
//! | `0x45400000` | those of the second's |
//! | `0x46000000` | what is on the screen |
//! | `0x47000000` | what is not yet written of the record of a guest |
//! | `0x47fff000` | which of [`WORKS`] the runs are to have |
//! | `0x48000000` | the boot bundle, with a manifest for each run and what the guests start from |
//! | `0x50000000` | the guests' RAM, where the manifests say |

#![allow(unsafe_code)]

use core::ffi::CStr;
use core::fmt::Write;
use core::panic::PanicInfo;

use odo_core_device_tree::RAM_BASE;
use odo_core_exception::Interrupted;
use odo_core_lifecycle::{self as lifecycle, Action, Event, Lifecycle, Rate};
use odo_core_power::Call;
use odo_core_system_register::IdRegister;
use odo_disk::Store;
use odo_kernel_loader::Work as Room;
use odo_monitor::start::prepare;
use odo_monitor::{
    Backends, Board, Capacity, Console, End, Exited, Interface, Machine, Offer, Progress, Queue,
    Reply, Turn, Virtio, INTERFACE_BASE, MOST_PROCESSORS, QUEUES,
};
use odo_types::{Ipa, Untrusted, VcpuId};
use odo_untrusted::open;

use crate::described::{Described, Files, Run};
use crate::desktop::{Desktop, SLOTS, SLOTS_SIZE};
use crate::disk::{Disk, Sectors, STORE};
use crate::entropy::Entropy;
use crate::hardware::{
    check_stack, clean, count, finish, give, hold, identification, mark_stack, memory, put, read,
    run, start_processor, stop, ticks_per_second, time, write, Exit, Host, Lock, Registers, Signal,
    Window, MOST_GUESTS,
};
use crate::interrupts;
use crate::network::{self, Network};
use crate::shown::{ALONE, BESIDE};
use crate::sockets::{self, Sockets};
use crate::terminal::{self, Person, Terminal};
use crate::trace::{self, Kind, Of};
use crate::workplace::{Workplace, FRAME, WORKPLACE};

/// Where the content of the disk is.  No manifest says what is on one.
const DISK: u64 = 0x43e0_0000;
const DISK_SIZE: u64 = 0xa0_0000;
/// Where the pictures of the first guest's window are.  Those of the second's follow.
const PICTURES: u64 = 0x4480_0000;
/// Where the screen's content is.
const SCREEN: u64 = 0x4600_0000;
/// Where what is not yet written of a record is.
const RECORD: u64 = 0x4700_0000;
const RECORD_SIZE: u64 = 0x10_0000;
/// Where the number is that says which of [`WORKS`] is wanted.
const WANTED: u64 = 0x47ff_f000;
/// Where the bundle is, and the most it can be.
const BUNDLE: u64 = 0x4800_0000;
const LONGEST_BUNDLE: u64 = 0x800_0000;

/// What the bench can do: of `odo-bench-guest`, of Linux alone, of two of them side by side, of a
/// distribution on its own disk that is started again once, of the same that is not, of a guest that
/// attacks everything with one beside it that must not notice, and of three that share a terminal.
const WORKS: [Work; 7] = [
    Work::in_memory(&[
        &[&[End::Reset]],
        &[&[End::Shutdown]],
        &[&[End::Unclaimed]],
        &[&[End::Reset; 4]],
        &[&[End::Hung; 2]],
    ]),
    Work::in_memory(&[&[&[End::Reset]], &[&[End::Shutdown]]]),
    Work::in_memory(&[&[&[End::Shutdown], &[End::Hung, End::Shutdown]]]),
    Work {
        ends: &[&[&[End::Reset, End::Shutdown]]],
        disk: Some(c"disk"),
        record: None,
        typed: true,
    },
    Work {
        ends: &[&[&[End::Shutdown]]],
        disk: Some(c"disk"),
        record: None,
        typed: true,
    },
    Work {
        ends: &[&[&[End::Shutdown], &[]]],
        disk: None,
        record: Some(c"record"),
        typed: false,
    },
    Work {
        ends: &[&[
            &[End::Shutdown],
            &[End::Reset, End::Shutdown],
            &[End::Shutdown],
        ]],
        disk: None,
        record: None,
        typed: true,
    },
];

/// Some runs.  Everything else about their guests is in the manifests.
struct Work {
    /// How each run's guests must end, one after another each time they are started.  After the last
    /// the bench stops a guest, whatever its manifest says.
    ends: &'static [Ends],
    /// The file on the host that is the disk.  Without one, the disk is in memory.
    disk: Option<&'static CStr>,
    /// The file on the host, empty at first, for a record of what the first guest does.
    record: Option<&'static CStr>,
    /// Whether somebody on the host is at the terminal that the guests' consoles share.
    typed: bool,
}

/// How each guest of a run must end.  One with no end runs until all others had their last.
type Ends = &'static [&'static [End]];

impl Work {
    const fn in_memory(ends: &'static [Ends]) -> Self {
        Self {
            ends,
            disk: None,
            record: None,
            typed: false,
        }
    }
}

/// How often a guest that ends by itself is started again: one time every five seconds, and two at
/// once if there was none before.
fn restarts() -> Rate {
    let cost = 5 * ticks_per_second();
    Rate::new(cost, 2 * cost).unwrap_or_else(|| stop(format_args!("bench: no such rate")))
}

/// For how many seconds a guest is held, how many it has run by then, and how many times longer it runs
/// before the next time.
const HELD: u64 = 3;
const HELD_AFTER: u64 = 1;
const HELD_LATER: u64 = 8;

/// How many of the machine's processors a run needs: up to the last that a guest has.
fn processors(run: &Run) -> u32 {
    let ends = run
        .iter()
        .flatten()
        .map(|guest| guest.first + guest.board.processors);
    ends.max().unwrap_or(0)
}

/// A guest that runs.
struct Guest {
    processors: u32,
    /// The machine's processor that is its first.
    first: u32,
    machine: Machine,
    served: Served,
    life: Lifecycle,
    /// How often it ended.
    ends: usize,
    pause: Pause,
    /// Where each processor that was started, and has not begun, is to begin.
    starts: [Option<Start>; MOST_PROCESSORS],
    exits: u64,
    ended: Option<End>,
    /// Whether the bench ended it, since nobody else runs any more.
    alone: bool,
    printer: Printer,
}

/// The next time that a guest is held.
struct Pause {
    /// What the guest counts when it is to be held.
    at: u64,
    /// The processors that stopped for it, a bit for each.
    stopped: u32,
    /// The system's count when the guest goes on, once all of them did.
    until: Option<u64>,
}

/// What serves the guest's devices.
struct Served {
    /// The guest's number.
    guest: usize,
    /// Where the guest's RAM is, which has the devices' pools.
    ram: u64,
    disk: Disk,
    variables: Disk,
    network: Network,
    terminal: Terminal,
    entropy: Entropy,
    sockets: Sockets,
    /// Its window, if it has one.
    desktop: Option<Desktop>,
    /// Which of the devices have queues in its memory.
    working: [bool; Virtio::ALL.len()],
}

impl Served {
    /// Notes whether a device uses the guest's memory.
    fn uses(&mut self, device: Virtio, now: bool) {
        if let Some(works) = self.working.get_mut(device.place()) {
            *works = now;
        }
    }

    /// Does some of what waits.  Whether more may wait, and in how many ticks something else will.
    fn serve(&mut self, machine: &mut Machine) -> (bool, Option<u64>) {
        // Each has its turn, also when the other has more.
        let shown = self
            .desktop
            .as_mut()
            .is_some_and(|desktop| desktop.serve(machine));
        let (filled, wait) = self.entropy.serve(machine);
        let (moved, patience) = self.sockets.serve(machine);
        let more = self.disk.serve(machine)
            | self.variables.serve(machine)
            | self.network.serve(machine)
            | self.terminal.serve(machine)
            | moved
            | filled
            | shown;
        // Nothing interrupts the bench when somebody types on the host.
        let look = self.terminal.is_open().then(|| ticks_per_second() / 200);
        (more, wait.into_iter().chain(patience).chain(look).min())
    }
}

impl Backends for Served {
    fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; QUEUES]) {
        self.uses(device, true);
        // What says how many entries a queue has is 0 for one that is not there.
        let mut said = [0; 1 + 4 * QUEUES];
        let (all, areas) = said.split_at_mut(1);
        all.fill(features);
        for (areas, queue) in areas.as_chunks_mut().0.iter_mut().zip(queues) {
            if let Some(queue) = queue {
                let [descriptors, available, used] =
                    [queue.descriptors, queue.available, queue.used].map(Ipa::raw);
                *areas = [queue.size.into(), descriptors, available, used];
            }
        }
        Of::device(self.guest, device).note(Kind::START, &said);
        // Only the sockets have a third.
        let [first, second, _] = queues;
        match (device, queues) {
            (Virtio::Disk, [Some(queue), ..]) => self.disk.start(features, &queue),
            (Virtio::Variables, [Some(queue), ..]) => self.variables.start(features, &queue),
            (Virtio::Network, _) => self.network.start(features, [first, second]),
            (Virtio::Terminal, _) => self.terminal.start(features, [first, second]),
            (Virtio::Entropy, [Some(queue), ..]) => self.entropy.start(features, &queue),
            (Virtio::Socket, _) => self.sockets.start(features, queues),
            (Virtio::Disk | Virtio::Variables | Virtio::Entropy, _) => {}
            _ => {
                if let Some(desktop) = &mut self.desktop {
                    desktop.start(device, features, [first, second]);
                }
            }
        }
    }

    fn notify(&mut self, device: Virtio, queue: usize) {
        let of = Of::device(self.guest, device).queue(queue);
        of.note(Kind::NOTIFY, &[]);
        match device {
            Virtio::Disk => self.disk.notify(),
            Virtio::Variables => self.variables.notify(),
            Virtio::Network => self.network.notify(),
            Virtio::Terminal => self.terminal.notify(),
            Virtio::Entropy => self.entropy.notify(),
            Virtio::Socket => Sockets::notify(),
            _ => {
                if let Some(desktop) = &mut self.desktop {
                    desktop.notify(device);
                }
            }
        }
    }

    fn release(&mut self, device: Virtio) {
        self.uses(device, false);
        match device {
            Virtio::Disk => self.disk.release(),
            Virtio::Variables => self.variables.release(),
            Virtio::Network => self.network.release(),
            Virtio::Terminal => self.terminal.release(),
            Virtio::Entropy => self.entropy.release(),
            Virtio::Socket => self.sockets.release(),
            _ => {
                if let Some(desktop) = &mut self.desktop {
                    desktop.release(device);
                }
            }
        }
        // Not before: another guest's processor may be moving packets of this one's until then.
        Of::device(self.guest, device).note(Kind::RELEASE, &[]);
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
/// What served each guest in the last run, for the next.
static KEPT: [Lock<Option<Served>>; MOST_GUESTS] = [const { Lock::new(None) }; MOST_GUESTS];
/// The run.
static RUN: Lock<Run> = Lock::new([None; MOST_GUESTS]);
/// How its guests must end, what they start from, and the room to unpack that in.
static ENDS: Lock<Ends> = Lock::new(&[]);
static FILES: Lock<Option<Files>> = Lock::new(None);
static ROOM: Lock<Room> = Lock::new(Room::new());
/// Raised by each processor of a guest but the first when it is done with one life of the guest, and
/// by the first when the guest has another or had its last.
static LEFT: [Signal; MOST_GUESTS] = [const { Signal::new() }; MOST_GUESTS];
static DECIDED: [Signal; MOST_GUESTS] = [const { Signal::new() }; MOST_GUESTS];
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
        take_part(&run, cpu);
        DONE.raise();
    }
    stop(format_args!("bench: too many runs"))
}

/// Runs a guest on one of the machine's processors, if the run has one for it.
fn take_part(run: &Run, cpu: u32) {
    let whole: u32 = run
        .iter()
        .flatten()
        .map(|guest| guest.board.processors)
        .sum();
    for (guest, described) in run.iter().enumerate() {
        let Some(described) = described else {
            continue;
        };
        let Described { first, board, .. } = described;
        if (*first..first + board.processors).contains(&cpu) {
            for life in 1.. {
                Processor::new(guest, cpu - first).run(whole == 1);
                if !goes_on(guest, described, cpu - first, life) {
                    break;
                }
            }
        }
    }
    check_stack(cpu);
}

/// After life number `life` of a guest in this run, once for each of its processors: whether it has
/// another.
fn goes_on(number: usize, described: &Described, processor: u32, life: u64) -> bool {
    let (Some(left), Some(decided)) = (LEFT.get(number), DECIDED.get(number)) else {
        stop(format_args!("bench: no guest {number}"));
    };
    if processor == 0 {
        // Nothing of it runs any more, so its memory can be another's.
        left.wait_for(life * u64::from(described.board.processors - 1));
        follow(number, described);
        decided.raise();
    } else {
        left.raise();
        decided.wait_for(life);
    }
    // Not what the guest does now: it may have ended again before all its processors came by here.
    let expected = ENDS.take().get(number).copied().unwrap_or_default();
    usize::try_from(life).is_ok_and(|life| life < expected.len())
}

/// Does what is to be done about a guest that ended: starts it again, or leaves it.
fn follow(number: usize, described: &Described) {
    let Some(mut ended) = guest(number).take().take() else {
        stop(format_args!("bench: no guest {number}"));
    };
    ended.printer.end_line();
    let expected = ENDS.take().get(number).copied().unwrap_or_default();
    let Some(end) = ended.ended else {
        stop(format_args!("bench: guest {number} did not end"));
    };
    {
        let _taken = PRINTS.take();
        let _ = writeln!(Host, "bench: {end:?} after {} exits", ended.exits);
    }
    if ended.alone {
        *guest(number).take() = Some(ended);
        return;
    }
    if expected.get(ended.ends) != Some(&end) {
        stop(format_args!(
            "bench: expected {:?}",
            expected.get(ended.ends)
        ));
    }
    ended.ends += 1;
    if ended.ends == expected.len() {
        let _ = ended.life.happens(count(), Event::Stop);
        *guest(number).take() = Some(ended);
        end_the_rest();
        return;
    }
    let why = match end {
        End::Shutdown => lifecycle::End::Shutdown,
        End::Reset => lifecycle::End::Reset,
        End::Unclaimed | End::Unexpected => lifecycle::End::Broken,
        End::Hung => lifecycle::End::Hung,
    };
    let mut action = ended.life.happens(count(), Event::Ended(why));
    while let Some(ticks) = ended.life.delay(count()) {
        interrupts::wait_until(count() + ticks);
        action = ended.life.happens(count(), Event::Due);
    }
    if action != Action::Start {
        stop(format_args!("bench: guest {number} is not started again"));
    }
    let begun = begin(described, number, ended);
    *guest(number).take() = Some(begun);
}

/// After the last end of a guest: ends those that run only as long as others do, if no other does.
fn end_the_rest() {
    let ends = *ENDS.take();
    let had_all = |(number, ends): (usize, &&[End])| {
        let taken = guest(number).take();
        taken.as_ref().is_some_and(|guest| guest.ends == ends.len())
    };
    // One that is being started again is not there now.
    if !ends.iter().enumerate().all(had_all) {
        return;
    }
    for (number, _) in ends.iter().enumerate().filter(|(_, ends)| ends.is_empty()) {
        if let Some(rest) = guest(number).take().as_mut() {
            rest.ended = Some(End::Shutdown);
            rest.alone = true;
            for processor in rest.first..rest.first + rest.processors {
                interrupts::call(processor);
            }
        }
    }
}

/// Runs the guests that QEMU put in memory, as their manifests say.
fn first() -> ! {
    // SAFETY: QEMU wrote the number, or nothing did, and nothing else is there.
    let wanted = unsafe { memory(WANTED, 8) };
    let Work {
        ends,
        disk,
        record,
        typed,
    } = wanted
        .first_chunk()
        .and_then(|bytes| usize::try_from(u64::from_le_bytes(*bytes)).ok())
        .and_then(|number| WORKS.get(number))
        .unwrap_or_else(|| stop(format_args!("bench: no such runs")));
    // SAFETY: QEMU wrote the bundle, and nothing else is there.
    let files = Files::new(unsafe { memory(BUNDLE, LONGEST_BUNDLE) });
    if files.runs().count() != ends.len() {
        stop(format_args!("bench: not a manifest for each run"));
    }
    let store = disk.map_or_else(
        // SAFETY: nothing else is there.
        || Sectors::Memory(unsafe { memory(DISK, DISK_SIZE) }),
        Sectors::of_file,
    );
    if let Some(record) = record {
        // SAFETY: nothing else is there.
        trace::begin(record, unsafe { memory(RECORD, RECORD_SIZE) });
    }
    if *typed {
        terminal::open(ends.iter().map(|ends| ends.len()).max().unwrap_or(0));
    }
    let there = store.capacity();
    if files
        .disks()
        .any(|sectors| sectors != 0 && sectors != there)
    {
        stop(format_args!("bench: the disk has {there} sectors"));
    }
    *STORE.take() = Some(store);
    *FILES.take() = Some(files);
    let most = files.runs().map(|run| processors(&run)).max().unwrap_or(0);
    (1..most).for_each(start_processor);
    // A machine that restarts keeps its disk.  The first run has new machines.
    let mut restarted = false;
    for (n, (run, ends)) in (1..).zip(files.runs().zip(*ends)) {
        if let (false, Some(store)) = (restarted, STORE.take().as_mut()) {
            store.renew();
        }
        // SAFETY: nothing else is there.
        let frame = unsafe { Window::new(SCREEN, FRAME) };
        network::begin(&run);
        sockets::begin(&run);
        LEFT.iter().chain(&DECIDED).for_each(Signal::clear);
        *ENDS.take() = ends;
        *WORKPLACE.take() = Workplace::new(frame, &run);
        let count = run.iter().flatten().count();
        if count != ends.len() {
            stop(format_args!("bench: {count} guests, not {}", ends.len()));
        }
        let beside = count > 1;
        for ((number, described), kept) in run.iter().enumerate().zip(&KEPT) {
            let Some(described) = described else {
                continue;
            };
            let served = kept
                .take()
                .take()
                .unwrap_or_else(|| served(number, described, *typed));
            if served.ram != described.ram {
                stop(format_args!("bench: guest {number}'s RAM has moved"));
            }
            let begun = begin(
                described,
                number,
                new(described, served, beside.then_some(number)),
            );
            *guest(number).take() = Some(begun);
        }
        *RUN.take() = run;
        BEGUN.raise();
        take_part(&run, 0);
        DONE.wait_for(n * u64::from(most - 1));
        for (number, kept) in (0..ends.len()).zip(&KEPT) {
            let Some(guest) = guest(number).take().take() else {
                stop(format_args!("bench: no guest"));
            };
            *kept.take() = Some(guest.served);
            restarted = guest.ended == Some(End::Reset);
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
    trace::end();
    let _ = writeln!(Host, "bench: every run ended as it should");
    finish(0)
}

/// A guest that was not started yet, with a machine that is not its own.  `beside` is its number if
/// it does not run alone.
fn new(described: &Described, served: Served, beside: Option<usize>) -> Guest {
    let board = &described.board;
    let mut life = Lifecycle::new(board.restarts, restarts());
    if life.happens(count(), Event::Start) != Action::Start {
        stop(format_args!("bench: a guest does not start"));
    }
    Guest {
        processors: board.processors,
        first: described.first,
        machine: machine(board, &served, 0),
        served,
        life,
        ends: 0,
        pause: Pause {
            at: 0,
            stopped: 0,
            until: None,
        },
        starts: [None; MOST_PROCESSORS],
        exits: 0,
        ended: None,
        alone: false,
        printer: Printer::new(beside),
    }
}

/// The machine of a guest that began at this count.
fn machine(board: &Board, served: &Served, start: u64) -> Machine {
    let capacity = Capacity {
        disk: served.disk.capacity(),
        variables: served.variables.capacity(),
    };
    Machine::new(board, capacity, start)
        .unwrap_or_else(|why| stop(format_args!("bench: no machine: {why:?}")))
}

/// Puts guest `number` in its RAM, which nothing uses any more, and gives it a machine that is new.
/// It keeps what is its own of its disks, how often it was started, and nothing else.
fn begin(described: &Described, number: usize, mut guest: Guest) -> Guest {
    let &Described {
        board,
        ref plan,
        ram: at,
        ..
    } = described;
    // What the last life left in the queues, or on the screen, is not this one's.
    let served = &mut guest.served;
    for device in Virtio::ALL {
        served.release(device);
    }
    if served.working.contains(&true) {
        stop(format_args!(
            "bench: a device still uses guest {number}'s memory"
        ));
    }
    let drawing = guest.printer.guest.and_then(|number| BESIDE.get(number));
    served.disk.start_fresh();
    served.variables.start_fresh();
    if let Some(desktop) = &mut served.desktop {
        desktop.clear(*drawing.unwrap_or(&ALONE));
    }
    let Some(files) = *FILES.take() else {
        stop(format_args!("bench: no files"));
    };
    let begin = {
        // SAFETY: nothing else is there, and the guest does not run now.
        let ram = unsafe { memory(at, board.ram) };
        ram.fill(0);
        let begin = prepare(&files.images(plan), &board, ram, &mut ROOM.take())
            .unwrap_or_else(|why| stop(format_args!("bench: not started: {why:?}")));
        clean(ram);
        begin
    };
    give(
        number,
        RAM_BASE.raw(),
        at,
        board.ram,
        INTERFACE_BASE.raw(),
        interrupts::VIRTUAL_CPU,
    );
    if guest.life.happens(count(), Event::Begun) != Action::Go {
        stop(format_args!("bench: guest {number} does not begin"));
    }
    Of::guest(number).note(Kind::BEGUN, &[guest.life.origin(), ticks_per_second()]);
    guest.served.entropy.note();
    let mut starts = [None; MOST_PROCESSORS];
    let [begins, ..] = &mut starts;
    *begins = Some(Start {
        entry: begin.entry.raw(),
        context: begin.tree.raw(),
    });
    Guest {
        machine: machine(&board, &guest.served, guest.life.origin()),
        pause: Pause {
            at: HELD_AFTER * ticks_per_second(),
            stopped: 0,
            until: None,
        },
        starts,
        exits: 0,
        ended: None,
        ..guest
    }
}

/// What serves a guest's devices, before its first run.  To be called once for each.  Somebody
/// `typing` on the host is at its console.
fn served(guest: usize, described: &Described, typing: bool) -> Served {
    let ram = described.ram;
    let devices = described.board.devices;
    let pool = |(base, size): (Ipa, u64)| {
        // SAFETY: a device's pool is in the guest's RAM, which this program has a reference to only
        // before a run.  The devices are served and asked only during one.
        (base, unsafe {
            Window::new(ram + (base.raw() - RAM_BASE.raw()), size)
        })
    };
    let desktop = described.window.map(|window| {
        let pictures = PICTURES + crate::hardware::number(guest) * SLOTS_SIZE;
        let expected = (pictures, SLOTS_SIZE);
        if window.pictures != expected || window.slots != crate::hardware::number(SLOTS) {
            stop(format_args!(
                "bench: not the room there is for guest {guest}'s pictures"
            ));
        }
        // SAFETY: nothing else is there.
        let slots = unsafe { Window::new(expected.0, expected.1) };
        Desktop::new(guest, slots, pool(devices.window_pool()).1)
    });
    let (base, disk_pool) = pool(devices.disk_pool());
    let disk = Disk::new(guest, Virtio::Disk, &described.parts, base, disk_pool);
    let (base, variables_pool) = pool(devices.variables_pool());
    let variables = &described.variables;
    let variables = Disk::new(guest, Virtio::Variables, variables, base, variables_pool);
    let (base, network_pool) = pool(devices.network_pool());
    let network = Network::new(guest, base, network_pool);
    let person = if typing { Person::Host } else { Person::Mirror };
    let (base, terminal_pool) = pool(devices.terminal_pool());
    let terminal = Terminal::new(guest, person, base, terminal_pool);
    let (base, entropy_pool) = pool(devices.entropy_pool());
    let entropy = Entropy::new(guest, base, entropy_pool);
    let (base, socket_pool) = pool(devices.socket_pool());
    Served {
        guest,
        ram,
        disk,
        variables,
        network,
        terminal,
        entropy,
        sockets: Sockets::new(guest, base, socket_pool),
        desktop,
        working: [false; Virtio::ALL.len()],
    }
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
    /// What its virtual timer's control register held when it stopped because the guest is held.
    held: Option<u64>,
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
            held: None,
        }
    }

    /// Runs the guest on this processor until the guest ends.  `alone` says that it has no
    /// other processor.
    fn run(mut self, alone: bool) {
        // The last run may have left it on.
        write!("cntv_ctl_el0", 0);
        interrupts::begin();
        while self.settle() {
            if self.doing != Doing::Running || self.held.is_some() {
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
        self.hold(guest);
        if self.held.is_some() {
            interrupts::turn_ends_at(guest.pause.until, true);
            return true;
        }
        let id = VcpuId::new(self.number);
        if let Some(Start { entry, context }) =
            guest.starts.get_mut(index(id)).and_then(Option::take)
        {
            hold(self.guest, self.number, guest.life.origin());
            interrupts::restart();
            self.registers = [0; 31];
            self.registers[0] = context;
            write!("elr_el2", entry);
            // EL1 with its own stack pointer, and every interrupt masked.
            write!("spsr_el2", 0x3c5);
            Of::guest(self.guest).note(Kind::ARRIVED, &[self.number.into()]);
            guest.machine.arrived(id);
            self.doing = Doing::Running;
        }
        let (more, wait) = guest.served.serve(&mut guest.machine);
        if more {
            interrupts::call(guest.first + self.number);
        }
        let now = count();
        // Read once: were it read again for the end of the turn, a timer that fires in
        // between would be neither offered to the guest nor able to end its turn.
        self.timer = interrupts::virtual_timer();
        let of = Of::guest(self.guest);
        of.note(Kind::SETTLE, &[self.number.into(), now, self.timer.into()]);
        let delay = match guest.machine.settle(id, now, self) {
            Ok(Turn::Goes(delay)) => {
                let given = delay.is_some().into();
                of.note(Kind::TURN, &[0, given, delay.unwrap_or(0)]);
                delay
            }
            Ok(Turn::Ends(end)) => {
                of.note(Kind::TURN, &[1, 0, 0]);
                guest.ended = Some(end);
                self.call_others(guest, |_, _| true);
                return false;
            }
            Err(why) => stop(format_args!("bench: not settled: {why:?}")),
        };
        self.call_others(guest, |guest, other| {
            let due = guest.machine.is_due(other);
            of.note(Kind::DUE, &[other.raw().into(), due.into()]);
            due || guest.starts.get(index(other)).is_some_and(Option::is_some)
        });
        if matches!(self.doing, Doing::Waiting | Doing::Suspended) && interrupts::offered() {
            if self.doing == Doing::Suspended {
                self.registers[0] = 0;
                guest.machine.woken(id);
            }
            self.doing = Doing::Running;
        }
        // One that runs may never leave, and is held all the same.  One that waits runs before that.
        let counted = now.saturating_sub(guest.life.origin());
        let pause = (self.doing == Doing::Running).then(|| guest.pause.at.saturating_sub(counted));
        let delay = delay.into_iter().chain(wait).chain(pause).min();
        interrupts::turn_ends_at(delay.map(|ticks| now.saturating_add(ticks)), self.timer);
        true
    }

    /// Stops this processor if the guest is to be held, and lets it go on if the guest does.  Its timer
    /// stands still meanwhile, and so does its count.
    fn hold(&mut self, guest: &mut Guest) {
        let now = count();
        let own = 1 << self.number;
        if guest.pause.stopped & own == 0
            && (guest.pause.stopped != 0 || now - guest.life.origin() >= guest.pause.at)
        {
            self.held = Some(read!("cntv_ctl_el0"));
            write!("cntv_ctl_el0", 0);
            guest.pause.stopped |= own;
            if guest.pause.stopped.count_ones() < guest.processors {
                self.call_others(guest, |_, _| true);
                return;
            }
            // None of them runs, so none has counted further than this.
            if guest.life.happens(count(), Event::Pause) != Action::Hold {
                stop(format_args!("bench: a guest is not held"));
            }
            guest.pause.until = Some(now + HELD * ticks_per_second());
            self.call_others(guest, |_, _| true);
        }
        if guest.pause.until.is_some_and(|until| until <= now) {
            if guest.life.happens(count(), Event::Resume) != Action::Go {
                stop(format_args!("bench: a guest does not go on"));
            }
            Of::guest(self.guest).note(Kind::RESUMED, &[guest.life.origin()]);
            guest.machine.resumed(guest.life.origin());
            guest.pause = Pause {
                at: guest.pause.at * HELD_LATER,
                stopped: 0,
                until: None,
            };
            self.call_others(guest, |_, _| true);
        }
        if guest.pause.stopped & own == 0 {
            if let Some(control) = self.held.take() {
                write!("cntvoff_el2", guest.life.origin());
                write!("cntv_ctl_el0", control);
            }
        }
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
        self.note_exit();
        let reply = guest
            .machine
            .answer(id, self, &mut guest.printer, &mut guest.served);
        let note = |words: &[u64]| Of::guest(self.guest).note(Kind::REPLY, words);
        match reply {
            Reply::Resume { value, advance: by } => {
                note(&[0, value.is_some().into(), value.unwrap_or(0), by.into()]);
                if let (Some(value), Some(register)) = (value, self.named()) {
                    *register = value;
                }
                advance(by);
            }
            Reply::Return(value) => {
                note(&[1, value]);
                self.registers[0] = value;
            }
            Reply::Hold => {
                note(&[2]);
                self.doing = Doing::Suspended;
            }
            Reply::Start {
                processor,
                entry,
                context,
            } => {
                let Some(start) = guest.starts.get_mut(index(processor)) else {
                    stop(format_args!("bench: no processor {processor:?}"));
                };
                let (entry, context) = (entry.raw(), open(context));
                note(&[3, processor.raw().into(), entry, context]);
                *start = Some(Start { entry, context });
                self.registers[0] = 0;
            }
            Reply::Stop => {
                note(&[4]);
                write!("cntv_ctl_el0", 0);
                self.doing = Doing::Off;
            }
            Reply::Enter(entry) => {
                let far = entry.far.map(open);
                let words = [entry.pc, entry.status, entry.elr, entry.spsr, entry.esr].map(open);
                let [pc, status, elr, spsr, esr] = words;
                let given = far.is_some().into();
                note(&[5, pc, status, elr, spsr, esr, given, far.unwrap_or(0)]);
                write!("elr_el2", pc);
                write!("spsr_el2", status);
                write!("elr_el1", elr);
                write!("spsr_el1", spsr);
                write!("esr_el1", esr);
                if let Some(far) = far {
                    write!("far_el1", far);
                }
            }
            Reply::End(end) => {
                note(&[6]);
                guest.ended = Some(end);
                self.call_others(guest, |_, _| true);
            }
        }
    }

    /// Writes down what the exit is.
    fn note_exit(&self) {
        let [x0, x1, x2, x3, ..] = self.registers;
        let operand = self.registers.get(Self::number()).copied().unwrap_or(0);
        let words = [
            self.number.into(),
            read!("esr_el2"),
            open(self.accessed()).raw(),
            operand,
            x0,
            x1,
            x2,
            x3,
            read!("elr_el2"),
            read!("spsr_el2"),
            read!("far_el2"),
            read!("vbar_el1"),
            read!("sctlr_el1"),
        ];
        Of::guest(self.guest).note(Kind::EXIT, &words);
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
        let progress = interrupts::progress(interrupt);
        let far = match progress {
            Progress::Offered => 0,
            Progress::Active => 1,
            Progress::Done => 2,
        };
        Of::guest(self.guest).note(Kind::PROGRESS, &[interrupt.into(), far]);
        progress
    }

    fn offer(&mut self, offer: Offer) {
        let source = offer.source.raw();
        let words = [offer.interrupt, source, offer.priority.into()].map(u64::from);
        Of::guest(self.guest).note(Kind::OFFER, &words);
        if !interrupts::offer(offer) {
            stop(format_args!("bench: no list register for {offer:?}"));
        }
    }

    fn take_back(&mut self, interrupt: u32) {
        Of::guest(self.guest).note(Kind::TAKE_BACK, &[interrupt.into()]);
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
        let value = identification(register.crm(), register.op2());
        let words = [register.crm().into(), register.op2().into(), value];
        Of::guest(self.guest).note(Kind::IDENTIFICATION, &words);
        value
    }

    fn count(&self) -> u64 {
        let now = count();
        Of::guest(self.guest).note(Kind::COUNT, &[now]);
        now
    }

    fn time(&self) -> u64 {
        let now = time();
        Of::guest(self.guest).note(Kind::TIME, &[now]);
        now
    }
}

/// Prints what a guest prints: at once if it is alone, since a prompt does not end its line,
/// and a line at a time if there is another, so that their lines do not mix.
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
        let Some(guest) = self.guest.filter(|_| length != 0) else {
            return;
        };
        let _taken = PRINTS.take();
        let _ = Host.write_fmt(format_args!("{}| ", guest + 1));
        self.line.iter().take(length).copied().for_each(put);
    }
}

impl Console for Printer {
    fn print(&mut self, byte: u8) {
        let Some(guest) = self.guest else {
            return put(byte);
        };
        Of::guest(guest).note(Kind::PRINTED, &[byte.into()]);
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
