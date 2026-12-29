// SPDX-License-Identifier: MIT
//! The console that a guest on the bench is typed to at.
//!
//! On Odo a person's terminal is at the other end, by a component of its own, which every guest shares
//! (`odo-console`).  Here that is the serial line of QEMU's machine, which `scripts/run_distribution.py` and
//! `scripts/run_shared_console.py` hold, or somebody made up:
//! they type back whatever the guest writes, with every bit turned over, and `odo-bench-init`
//! looks whether it all comes.

use odo_buffers::Supply;
use odo_console::Console;
use odo_core_memory_map::{MemoryMap, Use};
use odo_monitor::{Machine, Queue, Virtio, QUEUE};
use odo_types::{Ipa, VmId};

use crate::hardware::{stop, Lock, Serial, Window, MOST_GUESTS};
use crate::queue::{Areas, Pool, SharedRings};
use crate::trace::{Kind, Of};

/// The most pieces of text moved one way at once.
const AT_ONCE: usize = 8;

/// The most that is typed and that the guest has not taken.
const ROOM: usize = 4096;

/// Who is at the other end.
pub(crate) enum Person {
    /// Whoever holds the serial line of QEMU's machine, at one terminal for all guests.
    Host,
    /// Somebody who types back what they read, turned over.
    Mirror,
}

/// The terminal that guests share.
struct Shared {
    console: Console,
    serial: Serial,
    /// What was typed for each guest.
    typed: [Typed; MOST_GUESTS],
}

static SHARED: Lock<Option<Shared>> = Lock::new(None);

/// Opens the terminal for this many guests.
pub(crate) fn open(guests: usize) {
    let console = Console::new(guests).filter(|_| guests <= MOST_GUESTS);
    let Some(mut console) = console else {
        stop(format_args!("bench: no terminal for {guests} guests"));
    };
    let mut serial = Serial::open();
    console.greet(|text| serial.write(text));
    *SHARED.take() = Some(Shared {
        console,
        serial,
        typed: [const { Typed::NEW }; MOST_GUESTS],
    });
}

impl Shared {
    /// Takes what was typed.  Each byte goes to the guest that is chosen, if it has room, and is lost if not: a guest
    /// that reads nothing is not to keep a person from leaving it.
    fn listen(&mut self) {
        for _ in 0..ROOM {
            let Some(byte) = self.serial.get() else {
                break;
            };
            let serial = &mut self.serial;
            let to = self.console.take(byte, |text| serial.write(text));
            let to = to.and_then(|to| self.typed.get_mut(usize::try_from(to.raw()).ok()?));
            if let Some(typed) = to {
                typed.add(byte);
            }
        }
    }
}

/// What was typed for a guest.
struct Typed {
    bytes: [u8; ROOM],
    /// Where what waits begins and ends.
    first: usize,
    end: usize,
}

impl Typed {
    const NEW: Self = Self {
        bytes: [0; ROOM],
        first: 0,
        end: 0,
    };

    /// One more byte.  Whether there was room.
    fn add(&mut self, byte: u8) -> bool {
        if self.end == ROOM && self.first != 0 {
            // The room of what was taken.
            self.bytes.copy_within(self.first.., 0);
            (self.first, self.end) = (0, ROOM - self.first);
        }
        let place = self.bytes.get_mut(self.end);
        let fits = place.is_some();
        if let Some(place) = place {
            *place = byte;
            self.end += 1;
        }
        fits
    }

    fn clear(&mut self) {
        (self.first, self.end) = (0, 0);
    }
}

impl Supply for Typed {
    fn waiting(&self) -> &[u8] {
        self.bytes.get(self.first..self.end).unwrap_or_default()
    }

    fn pass(&mut self, count: usize) {
        self.first += count;
        if self.first >= self.end {
            self.clear();
        }
    }
}

type Queues = odo_terminal::Terminal<QUEUE, { QUEUE.div_ceil(64) }>;

/// The device and its driver's queues.
pub(crate) struct Terminal {
    machine: VmId,
    of: Of,
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
    map: MemoryMap<1>,
    serving: Option<(Queues, [Option<Areas>; 2])>,
    /// Whether the guest may have written something.
    sends: bool,
    person: Person,
    /// What somebody made up types.
    typed: Typed,
}

impl Terminal {
    /// The device of a guest that has this pool at `base`.
    pub(crate) fn new(guest: usize, person: Person, base: Ipa, pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, base, pool.size()).is_err() {
            stop(format_args!("bench: no pool for the console"));
        }
        Self {
            machine: VmId::new(u32::try_from(guest).unwrap_or(u32::MAX)),
            of: Of::device(guest, Virtio::Terminal),
            pool,
            base,
            map,
            serving: None,
            sends: false,
            person,
            typed: Typed::NEW,
        }
    }

    /// Whether somebody may type at any time, and this has to be asked to know.
    pub(crate) const fn is_open(&self) -> bool {
        matches!(self.person, Person::Host)
    }

    /// Moves some text, and tells the machine what came of it.  Whether more may wait.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> bool {
        let Self {
            machine: number,
            of,
            pool,
            map,
            serving,
            sends,
            person,
            typed,
            ..
        } = self;
        let mut shared = match person {
            Person::Host => Some(SHARED.take()),
            Person::Mirror => None,
        };
        let mut shared = shared.as_mut().and_then(|shared| shared.as_mut());
        // A person can choose a guest that has no driver yet.
        if let Some(shared) = shared.as_deref_mut() {
            shared.listen();
        }
        let Some((queues, places)) = serving else {
            return false;
        };
        let of = *of;
        let [incoming, outgoing] = [0, 1].map(|queue| {
            let areas = places.get(queue).copied().flatten()?;
            Some(SharedRings {
                pool: *pool,
                areas,
                of: of.queue(queue),
            })
        });
        let [mut taken, mut given] = [1, 0].map(|queue| Pool(*pool, of.queue(queue)));
        let sent = outgoing.filter(|_| *sends).map(|mut rings| {
            let out = |text: &[u8]| {
                of.bytes(Kind::SAID, &[], text);
                if let Some(Shared {
                    console, serial, ..
                }) = shared.as_deref_mut()
                {
                    return console.write(*number, text, |text| serial.write(text));
                }
                // What there is no room for is lost, and a guest that looks for it sees that.
                let mut added = 0;
                for byte in text {
                    added += usize::from(typed.add(!byte));
                }
                let new = typed.bytes.get(typed.end - added..typed.end);
                of.bytes(Kind::TOLD, &[], new.unwrap_or_default());
            };
            queues.send(map, &mut rings, &mut taken, out, AT_ONCE)
        });
        let typed = shared
            .and_then(|shared| shared.typed.get_mut(usize::try_from(number.raw()).ok()?))
            .unwrap_or(typed);
        // Once the driver broke a rule in one queue, the other is not looked at.
        let whole = !matches!(sent, Some(Err(_)));
        let received = incoming
            .filter(|_| whole)
            .map(|mut rings| queues.receive(map, &mut rings, &mut given, typed, AT_ONCE));
        let (Ok(sent), Ok(received)) = (sent.transpose(), received.transpose()) else {
            *serving = None;
            of.broken(machine, Virtio::Terminal);
            return false;
        };
        *sends = sent.is_some_and(|sent| sent.more);
        let mut more = false;
        for served in sent.into_iter().chain(received) {
            if served.signal {
                of.answered(machine, Virtio::Terminal);
            }
            more |= served.more;
        }
        more
    }

    /// The guest's driver starts it.
    pub(crate) fn start(&mut self, features: u64, queues: [Option<Queue>; 2]) {
        let places = queues.map(|queue| queue.map(|queue| Areas::new(&queue, self.base)));
        let sizes = queues.map(|queue| queue.map(|queue| queue.size));
        self.serving = Queues::start(sizes, features).map(|queues| (queues, places));
        self.sends = true;
    }

    /// There may be text to take, or room for some that was typed.
    pub(crate) fn notify(&mut self) {
        self.sends = true;
    }

    /// Lets go of the queues, and of what was typed for this driver.
    pub(crate) fn release(&mut self) {
        self.serving = None;
        self.sends = false;
        self.typed.clear();
        if matches!(self.person, Person::Host) {
            if let Some(shared) = SHARED.take().as_mut() {
                let place = usize::try_from(self.machine.raw()).ok();
                if let Some(typed) = place.and_then(|place| shared.typed.get_mut(place)) {
                    typed.clear();
                }
                let serial = &mut shared.serial;
                shared.console.end(self.machine, |text| serial.write(text));
            }
        }
    }
}
