// SPDX-License-Identifier: MIT
//! A virtio keyboard's or pointer's backend: it gives a guest the events that it is to hear.
//!
//! Who hears what is decided before an event gets here, by the core of `odo-core-focus`.  What
//! a device of this kind may say, and how, is the core's of `odo-core-virtio-input`.  What is
//! left is to keep the events until the guest's driver has room for them.
//!
//! **Nobody waits for a guest.**  A guest that takes no events fills its own device's room, and
//! then the device drops what comes.  When there is room again it tells the guest what is so
//! now: which keys went down or up in the meantime, and where the pointer is.  So a guest can
//! miss that a key was pressed, but not believe that a key is held which is not.  What a wheel
//! turned in the meantime is lost.
//!
//! It allocates nothing.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{length, Bytes, Memory, Served};
use odo_core_focus::Keys;
use odo_core_memory_map::MemoryMap;
use odo_core_virtio_input::{Event, Kind};
use odo_core_virtqueue::{Chain, Refusal, Rings, Virtqueue};

/// The events that a device has not told its guest yet, at most `E` of them.
#[derive(Clone, Debug)]
struct Waiting<const E: usize> {
    events: [Event; E],
    first: usize,
    count: usize,
}

impl<const E: usize> Waiting<E> {
    const EMPTY: Self = Self {
        events: [Event::Report; E],
        first: 0,
        count: 0,
    };

    /// Puts an event after the others, and says whether there was room.
    fn put(&mut self, event: Event) -> bool {
        // Neither number is more than `E`.
        let place = self.first.saturating_add(self.count).checked_rem(E);
        let place = place.filter(|_| self.count < E);
        let Some(place) = place.and_then(|place| self.events.get_mut(place)) else {
            return false;
        };
        *place = event;
        self.count = self.count.saturating_add(1);
        true
    }

    /// The event that is next.
    fn next(&self) -> Option<Event> {
        self.events
            .get(self.first)
            .copied()
            .filter(|_| self.count > 0)
    }

    /// The next was told.
    fn pass(&mut self) {
        self.first = self.first.saturating_add(1).checked_rem(E).unwrap_or(0);
        self.count = self.count.saturating_sub(1);
    }
}

/// A keyboard or a pointer, with room for `E` events, at least 4: telling where the pointer is
/// takes two, and what is told besides must get on.
#[derive(Clone, Debug)]
pub struct Input<const E: usize> {
    kind: Kind,
    waiting: Waiting<E>,
    /// What the guest believes to be held once it was told all that waits.
    told: Keys,
    /// What is held.
    held: Keys,
    /// Where the pointer is, from the left and from the top, once it was anywhere.
    place: [Option<Event>; 2],
    /// Whether an event was dropped that the guest was not told the outcome of.
    lost: bool,
    /// Whether the last event that waits, or was told, belongs with one that comes.
    open: bool,
}

impl<const E: usize> Input<E> {
    /// A device before the first event.
    #[must_use]
    pub const fn new(kind: Kind) -> Self {
        const { assert!(E >= 4) };
        Self {
            kind,
            waiting: Waiting::EMPTY,
            told: Keys::new(),
            held: Keys::new(),
            place: [None; 2],
            lost: false,
            open: false,
        }
    }

    /// The guest is to hear this, if it is the device's to say.
    pub fn hear(&mut self, event: Event) {
        if self.kind.encode(event).is_none() {
            return;
        }
        self.held.hear(event);
        let [across, downwards] = &mut self.place;
        match event {
            // What it ends was another device's to say.
            Event::Report if !self.open && !self.lost => return,
            Event::Across(_) => *across = Some(event),
            Event::Downwards(_) => *downwards = Some(event),
            Event::Report | Event::Key { .. } | Event::Wheel { .. } => {}
        }
        // What comes after a loss is told with its outcome.
        if !self.lost {
            self.say(event);
        }
    }

    /// The guest's driver starts, and believes nothing yet.
    pub fn restart(&mut self) {
        self.waiting = Waiting::EMPTY;
        self.told = Keys::new();
        self.open = false;
        self.lost = true;
    }

    /// Whether the guest is to hear something that it was not told.
    #[must_use]
    pub const fn is_waiting(&self) -> bool {
        self.waiting.count > 0 || self.lost
    }

    /// Has an event wait, or drops it if there is no room.
    fn say(&mut self, event: Event) {
        if self.waiting.put(event) {
            self.told.hear(event);
            self.open = event != Event::Report;
        } else {
            self.lost = true;
        }
    }

    /// Says what is so now, after a loss and once there is room.  If there is not enough, the
    /// rest is a loss again.
    fn settle(&mut self) {
        if !self.lost || self.waiting.count > 0 {
            return;
        }
        self.lost = false;
        for event in self.place.into_iter().flatten() {
            self.say(event);
        }
        let told = self.told.clone();
        let held = self.held.clone();
        told.settle(&held, |event| {
            // What comes after a loss would be told out of its order.
            if !self.lost {
                self.say(event);
            }
        });
        if self.open && !self.lost {
            self.say(Event::Report);
        }
    }

    /// The next event to tell the guest, as its driver reads it.
    fn next(&mut self) -> Option<[u8; odo_core_virtio_input::EVENT]> {
        self.settle();
        self.kind.encode(self.waiting.next()?)
    }
}

/// The two queues of a device whose driver runs it: at most `N` entries in each, for which a
/// walk needs `W` words.
#[derive(Debug)]
pub struct Queues<const N: usize, const W: usize> {
    /// Buffers for events, and then lights that the driver would set.
    queues: [Option<Virtqueue<N, W>>; 2],
    chain: Chain<N>,
}

impl<const N: usize, const W: usize> Queues<N, W> {
    /// The queues of a driver that agreed to `features` and enabled queues of these sizes, or
    /// `None` if one is too long.
    #[must_use]
    pub fn start(sizes: [Option<u32>; 2], features: u64) -> Option<Self> {
        let mut queues = [const { None }; 2];
        for (queue, size) in queues.iter_mut().zip(sizes) {
            if let Some(size) = size {
                *queue = Some(Virtqueue::new(size, features)?);
            }
        }
        Some(Self {
            queues,
            chain: Chain::new(),
        })
    }

    /// Tells the guest what waits, up to `most` events and as far as the driver gave buffers.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if one had no room for an event.  The driver is
    /// broken, and the device does nothing more until it is started again.
    pub fn tell<const E: usize, const R: usize>(
        &mut self,
        input: &mut Input<E>,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let [Some(queue), _] = &mut self.queues else {
            return Ok(NOTHING);
        };
        let mut more = true;
        for _ in 0..most {
            let Some(event) = input.next() else {
                more = false;
                break;
            };
            if queue.take(map, rings, &mut self.chain)? {
                if length(&self.chain, true) < EVENT.into() {
                    return Err(None);
                }
                Bytes::new(&self.chain, true).write(memory, &event);
                queue.give(rings, &mut self.chain, EVENT);
                input.waiting.pass();
            } else {
                more = queue.listen(rings)?;
                if !more {
                    break;
                }
            }
        }
        Ok(Served {
            signal: queue.signal(rings),
            more,
        })
    }

    /// Gives back what came in the queue for lights, up to `most` buffers, without a look at it:
    /// the device has none.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, as for [`Self::tell`].
    pub fn ignore_lights<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        most: usize,
    ) -> Result<Served, Refusal> {
        let [_, Some(queue)] = &mut self.queues else {
            return Ok(NOTHING);
        };
        let mut more = true;
        for _ in 0..most {
            if queue.take(map, rings, &mut self.chain)? {
                queue.give(rings, &mut self.chain, 0);
            } else {
                more = queue.listen(rings)?;
                if !more {
                    break;
                }
            }
        }
        Ok(Served {
            signal: queue.signal(rings),
            more,
        })
    }
}

/// The bytes in an event, as a count of what was written.
const EVENT: u32 = 8;

/// What a queue that the driver did not enable leaves to do.
const NOTHING: Served = Served {
    signal: false,
    more: false,
};
