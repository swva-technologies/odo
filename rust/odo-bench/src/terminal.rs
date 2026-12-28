// SPDX-License-Identifier: MIT
//! The console that a guest on the bench is typed to at.
//!
//! On Odo the user's terminal is at the other end, by a component of its own.  Here that is the
//! serial line of QEMU's machine, which `scripts/run_distribution.py` holds, or somebody made up:
//! they type back whatever the guest writes, with every bit turned over, and `odo-bench-init`
//! looks whether it all comes.

use odo_buffers::Supply;
use odo_core_memory_map::{MemoryMap, Use};
use odo_monitor::{Machine, Queue, Virtio, QUEUE, QUEUES};
use odo_types::Ipa;

use crate::hardware::{stop, Serial, Window};
use crate::queue::{Areas, Pool, SharedRings};

/// The most pieces of text moved one way at once.
const AT_ONCE: usize = 8;

/// The most that is typed and that the guest has not taken.
const ROOM: usize = 4096;

/// Who is at the other end.
pub(crate) enum Person {
    /// Whoever holds the serial line of QEMU's machine.
    Host(Serial),
    /// Somebody who types back what they read, turned over.
    Mirror,
}

/// What was typed for the guest.
struct Typed {
    bytes: [u8; ROOM],
    /// Where what waits begins and ends.
    first: usize,
    end: usize,
}

impl Typed {
    /// One more byte.  Whether there was room.
    fn add(&mut self, byte: u8) -> bool {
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
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
    map: MemoryMap<1>,
    serving: Option<(Queues, [Option<Areas>; QUEUES])>,
    /// Whether the guest may have written something.
    sends: bool,
    person: Person,
    typed: Typed,
}

impl Terminal {
    /// The device of a guest that has this pool at `base`.
    pub(crate) fn new(person: Person, base: Ipa, pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, base, pool.size()).is_err() {
            stop(format_args!("bench: no pool for the console"));
        }
        Self {
            pool,
            base,
            map,
            serving: None,
            sends: false,
            person,
            typed: Typed {
                bytes: [0; ROOM],
                first: 0,
                end: 0,
            },
        }
    }

    /// Whether somebody may type at any time, and this has to be asked to know.
    pub(crate) const fn is_open(&self) -> bool {
        self.serving.is_some() && matches!(self.person, Person::Host(_))
    }

    /// Moves some text, and tells the machine what came of it.  Whether more may wait.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> bool {
        let Self {
            pool,
            map,
            serving,
            sends,
            person,
            typed,
            ..
        } = self;
        let Some((queues, places)) = serving else {
            return false;
        };
        let [incoming, outgoing] =
            places.map(|areas| areas.map(|areas| SharedRings { pool: *pool, areas }));
        let mut memory = Pool(*pool);
        let sent = outgoing.filter(|_| *sends).map(|mut rings| {
            let out = |text: &[u8]| match person {
                Person::Host(serial) => text.iter().copied().for_each(|byte| serial.put(byte)),
                Person::Mirror => {
                    if !text.iter().all(|byte| typed.add(!byte)) {
                        stop(format_args!("bench: the guest does not read"));
                    }
                }
            };
            queues.send(map, &mut rings, &mut memory, out, AT_ONCE)
        });
        if let Person::Host(serial) = person {
            // What there is no room for stays on the line.
            while typed.end < ROOM {
                let Some(byte) = serial.get() else {
                    break;
                };
                typed.add(byte);
            }
        }
        let received =
            incoming.map(|mut rings| queues.receive(map, &mut rings, &mut memory, typed, AT_ONCE));
        let (Ok(sent), Ok(received)) = (sent.transpose(), received.transpose()) else {
            *serving = None;
            machine.broken(Virtio::Terminal);
            return false;
        };
        *sends = sent.is_some_and(|sent| sent.more);
        let mut more = false;
        for served in sent.into_iter().chain(received) {
            if served.signal {
                machine.answered(Virtio::Terminal);
            }
            more |= served.more;
        }
        more
    }

    /// The guest's driver starts it.
    pub(crate) fn start(&mut self, features: u64, queues: [Option<Queue>; QUEUES]) {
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
    }
}
