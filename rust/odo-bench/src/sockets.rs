// SPDX-License-Identifier: MIT
//! The sockets of the guests on the bench, and the relay between them.
//!
//! On Odo the relay is a component of its own, which sees the sockets' pool of each guest that it
//! serves and no other memory of theirs.  Here the processor of whichever guest told of something
//! moves the packets of all of them, and calls a processor of each other guest that is to be told.

use odo_core_memory_map::{MemoryMap, Use};
use odo_monitor::{Machine, Queue, Virtio, QUEUE, QUEUES};
use odo_socket::{Driver, Relay, Told};
use odo_types::Ipa;

use crate::described::Run;
use crate::hardware::{count, stop, ticks_per_second, Lock, Window, MOST_GUESTS};
use crate::interrupts;
use crate::queue::{Areas, Pool, SharedRings};
use crate::trace::Of;

/// The most pieces of packets of each guest that are moved at once.
const AT_ONCE: usize = 8;

/// For how many seconds a packet waits for a guest that takes none: longer than the bench holds one.
const PATIENCE: u64 = 5;

/// The relay of a run.
struct Between {
    relay: Relay<MOST_GUESTS, QUEUE, { QUEUE.div_ceil(64) }, SharedRings, Pool>,
    /// The machine's processor that is each guest's first.
    processors: [u32; MOST_GUESTS],
    /// What each guest's machine has yet to be told.
    told: [Told; MOST_GUESTS],
    /// Whether there may be something to move.
    waiting: bool,
    /// When a packet will have waited for long enough.
    until: Option<u64>,
}

/// Whoever takes this may have a guest already, and takes no other lock before it lets go of it.
static BETWEEN: Lock<Option<Between>> = Lock::new(None);

/// Before a run: a relay between its guests, by their manifest.
pub(crate) fn begin(run: &Run) {
    *BETWEEN.take() = Some(Between {
        relay: Relay::new(
            run.map(|guest| guest.map_or(0, |guest| guest.peers)),
            PATIENCE * ticks_per_second(),
        ),
        processors: run.map(|guest| guest.map_or(0, |guest| guest.first)),
        told: [Told::default(); MOST_GUESTS],
        waiting: false,
        until: None,
    });
}

/// The device of one guest.
pub(crate) struct Sockets {
    /// Whose it is.
    guest: usize,
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
}

impl Sockets {
    /// The device of a guest that has this pool at `base`.
    pub(crate) const fn new(guest: usize, base: Ipa, pool: Window) -> Self {
        Self { guest, pool, base }
    }

    /// Does something with the relay.
    fn with<T>(body: impl FnOnce(&mut Between) -> T) -> T {
        let mut taken = BETWEEN.take();
        let Some(between) = taken.as_mut() else {
            stop(format_args!("bench: no relay between the guests"));
        };
        body(between)
    }

    /// Moves some packets, and tells the machine what came of it.  Whether more may wait, and if
    /// a packet waits for a guest, in how many ticks to call again.
    pub(crate) fn serve(&self, machine: &mut Machine) -> (bool, Option<u64>) {
        let now = count();
        let (own, more, until) = Self::with(|between| {
            if between.waiting || between.until.is_some_and(|until| until <= now) {
                let odo_socket::Served { told, more, until } = between.relay.serve(AT_ONCE, now);
                between.waiting = more;
                between.until = until;
                for (guest, (told, new)) in between.told.iter_mut().zip(told).enumerate() {
                    told.signal |= new.signal;
                    told.broken |= new.broken;
                    let Some(processor) = between.processors.get(guest) else {
                        continue;
                    };
                    if guest != self.guest && (new.signal || new.broken) {
                        interrupts::call(*processor);
                    }
                }
            }
            let own = between.told.get_mut(self.guest).map(core::mem::take);
            (own.unwrap_or_default(), between.waiting, between.until)
        });
        let of = Of::device(self.guest, Virtio::Socket);
        // What was given back was so before the rule was broken: nothing is after that.
        if own.signal {
            of.answered(machine, Virtio::Socket);
        }
        if own.broken {
            of.broken(machine, Virtio::Socket);
        }
        (more, until.map(|until| until.saturating_sub(now)))
    }

    /// The guest's driver starts it.
    pub(crate) fn start(&self, features: u64, queues: [Option<Queue>; QUEUES]) {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, self.base, self.pool.size()).is_err() {
            stop(format_args!("bench: no pool for sockets"));
        }
        // Nothing is ever put in the third queue, which is for events.
        let [incoming, outgoing, _] = queues;
        let of = Of::device(self.guest, Virtio::Socket);
        let [incoming, outgoing] = [(incoming, 0), (outgoing, 1)].map(|(queue, number)| {
            let queue = queue?;
            let areas = Areas::new(&queue, self.base);
            let pool = self.pool;
            let of = of.queue(number);
            Some((queue.size, SharedRings { pool, areas, of }))
        });
        let driver = Driver {
            map,
            memory: Pool(self.pool, of),
            queues: [incoming, outgoing],
            features,
        };
        Self::with(|between| {
            if !between.relay.start(self.guest, driver) {
                stop(format_args!("bench: the sockets do not start"));
            }
            between.waiting = true;
        });
    }

    /// There may be packets to move, or room for some.
    pub(crate) fn notify() {
        Self::with(|between| between.waiting = true);
    }

    /// Lets go of the queues.
    pub(crate) fn release(&self) {
        Self::with(|between| {
            between.relay.release(self.guest);
            if let Some(told) = between.told.get_mut(self.guest) {
                *told = Told::default();
            }
            // What was on its way to this guest has nobody to go to now.
            between.waiting = true;
        });
    }
}
