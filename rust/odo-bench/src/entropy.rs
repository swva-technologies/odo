// SPDX-License-Identifier: MIT
//! The random numbers of a guest on the bench.
//!
//! On Odo they come from the board's own generator, by the component that has it.  Here the host
//! makes them.  What each guest may take in a second is limited in the same way.

use odo_buffers::Supply;
use odo_core_allowance::{Allowance, Rate};
use odo_core_memory_map::{MemoryMap, Use};
use odo_monitor::{Machine, Queue, Virtio, QUEUE};
use odo_types::Ipa;

use crate::hardware::{count, stop, ticks_per_second, File, Window};
use crate::queue::{Areas, Pool, SharedRings};
use crate::trace::{Kind, Of};

/// The most buffers filled at once.
const AT_ONCE: usize = 8;

/// How many bytes a guest gets in a second, and how many at once if it asked for none before.
pub(crate) const PER_SECOND: u64 = 4096;
const AT_FIRST: u64 = 4096;

/// How often in a second the device looks whether a guest that had its share may have more.
const LOOKS: u64 = 500;

/// How many are fetched from the host at once.
const FETCHED: usize = 256;

/// Bytes that the host made.
struct Fetched {
    of: Of,
    file: File,
    bytes: [u8; FETCHED],
    /// How many were given to the guest.
    given: usize,
}

impl Fetched {
    /// Some that nobody has.
    fn renew(&mut self) {
        if !self.file.read(0, &mut self.bytes) {
            stop(format_args!("bench: no random numbers"));
        }
        self.given = 0;
        self.of.bytes(Kind::TOLD, &[], &self.bytes);
    }
}

impl Supply for Fetched {
    fn waiting(&self) -> &[u8] {
        self.bytes.get(self.given..).unwrap_or_default()
    }

    fn pass(&mut self, count: usize) {
        self.given += count;
        if self.given >= FETCHED {
            self.renew();
        }
    }
}

type Filling = odo_entropy::Entropy<QUEUE, { QUEUE.div_ceil(64) }>;

/// The device and its driver's queue.
pub(crate) struct Entropy {
    of: Of,
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
    map: MemoryMap<1>,
    serving: Option<(Filling, Areas)>,
    /// Whether there may be buffers to fill.
    waiting: bool,
    fetched: Fetched,
    allowance: Allowance,
}

impl Entropy {
    /// The device of a guest that has this pool at `base`.
    pub(crate) fn new(guest: usize, base: Ipa, pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, base, pool.size()).is_err() {
            stop(format_args!("bench: no pool for random numbers"));
        }
        let cost = ticks_per_second() / PER_SECOND;
        let Some(rate) = Rate::new(cost, cost * AT_FIRST) else {
            stop(format_args!("bench: no such rate"));
        };
        let Some(file) = File::open(c"/dev/urandom") else {
            stop(format_args!("bench: the host has no random numbers"));
        };
        let mut fetched = Fetched {
            of: Of::device(guest, Virtio::Entropy),
            file,
            bytes: [0; FETCHED],
            given: 0,
        };
        fetched.renew();
        Self {
            of: Of::device(guest, Virtio::Entropy),
            pool,
            base,
            map,
            serving: None,
            waiting: false,
            fetched,
            allowance: Allowance::new(rate),
        }
    }

    /// Fills some buffers, and tells the machine what came of it.  Whether more may wait, and if
    /// the guest had its share, in how many ticks to call again.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> (bool, Option<u64>) {
        let Self {
            of,
            pool,
            map,
            serving,
            waiting,
            fetched,
            allowance,
            ..
        } = self;
        let Some((queue, areas)) = serving.as_mut().filter(|_| *waiting) else {
            return (false, None);
        };
        let (pool, areas, of) = (*pool, *areas, *of);
        let mut rings = SharedRings { pool, areas, of };
        let share = (allowance, count());
        let filled = queue.fill(
            map,
            &mut rings,
            &mut Pool(pool, of),
            fetched,
            share,
            AT_ONCE,
        );
        let Ok((served, wait)) = filled else {
            *serving = None;
            of.broken(machine, Virtio::Entropy);
            return (false, None);
        };
        if served.signal {
            of.answered(machine, Virtio::Entropy);
        }
        *waiting = served.more || wait.is_some();
        // Some bytes at once then, and not a turn for each.
        let wait = wait.map(|ticks| ticks.max(ticks_per_second() / LOOKS));
        (served.more, wait)
    }

    /// Writes down which numbers the guest is to have first.
    pub(crate) fn note(&self) {
        self.of.bytes(Kind::TOLD, &[], self.fetched.waiting());
    }

    /// The guest's driver starts it.
    pub(crate) fn start(&mut self, features: u64, queue: &Queue) {
        let filling = Filling::start(queue.size, features);
        self.serving = filling.map(|filling| (filling, Areas::new(queue, self.base)));
        self.waiting = true;
    }

    /// There may be buffers.
    pub(crate) fn notify(&mut self) {
        self.waiting = true;
    }

    /// Lets go of the queue.
    pub(crate) fn release(&mut self) {
        self.serving = None;
        self.waiting = false;
    }
}
