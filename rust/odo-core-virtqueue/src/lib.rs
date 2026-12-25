// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that takes buffers from a split virtqueue and
//! gives them back, `Odo.Core.Virtqueue`.
//!
//! **The memory is hostile.**  Another processor of the guest can rewrite any of
//! it between two reads.  So [`Virtqueue::take`] reads each word once, through
//! [`Rings`], and hands what it read to the core; what is checked is what is
//! used.  The loop is the one `Odo.Refinement.Virtqueue.walk` states:
//! `take_eq_spec` there proves that it accepts what `Odo.Spec.Virtqueue.take`
//! does, whatever each read returned, and `walk_bounded` that it reads no more
//! descriptors than the queue has.
//!
//! A chain comes out as a [`Chain`], whose [`Buffer`]s all lie in the guest's RAM.
//! It holds its head until [`Virtqueue::give`] takes it, so no chain is given back
//! twice.
//!
//! Neither side interrupts the other for every chain.  [`Virtqueue::signal`] says when
//! the driver must be told (`signal_eq_spec`, `signal_iff`), and [`Virtqueue::listen`]
//! is what a device calls before it sleeps, so that the driver wakes it
//! (`listen_hears`).

#![no_std]

use odo_core_memory_map::{Buffer, MemoryMap};
use odo_types::{Ipa, Untrusted};
use odo_untrusted::open;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The three areas of a queue in the guest's memory.
///
/// Every place and entry a [`Virtqueue`] asks for is below its size.  Each call is
/// one access: an implementation must not read a word again.
pub trait Rings {
    /// Reads the index of the available ring.  What the driver wrote before that
    /// index is seen by every later read (acquire).
    fn published(&mut self) -> Untrusted<u16>;

    /// Reads one place of the available ring.
    fn head(&mut self, place: usize) -> Untrusted<u16>;

    /// Reads one descriptor, as two little-endian words.
    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2];

    /// Writes one place of the used ring, as one little-endian word.
    fn put(&mut self, place: usize, element: u64);

    /// Writes the index of the used ring.  A driver that sees it sees every
    /// earlier write (release).
    fn publish(&mut self, index: u16);

    /// Reads the available ring's flags, or its `used_event` if `named`.  Every
    /// earlier write is seen by the driver before this read is made (a full barrier).
    fn wish(&mut self, named: bool) -> Untrusted<u16>;

    /// Writes the used ring's `avail_event`.  The driver sees it before any later read
    /// is made (a full barrier).
    fn listen(&mut self, index: u16);
}

/// The feature with which each side names the index it waits for
/// (`VIRTIO_F_EVENT_IDX`), as a bit of the features word.
pub const EVENT_INDEX: u64 = 1 << 29;

/// Why a chain was refused.  The driver is broken, and so the device must ask to be
/// reset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// An entry number is not below the queue's size.
    EntryOutOfRange,
    /// An entry was named twice.
    Cycle,
    /// A descriptor is indirect, which no device here offers.
    Indirect,
    /// A buffer the device reads follows one it writes.
    Order,
    /// A buffer is not in one region of RAM.
    OutOfBounds,
    /// The buffers come to more than 2^32 bytes.
    TooLong,
    /// The driver published more chains than the queue holds.
    Overrun,
}

/// One buffer of a chain.
#[derive(Debug, PartialEq, Eq)]
pub struct Element {
    /// Where it is in the guest's RAM.
    pub buffer: Buffer,
    /// Whether the device writes it, and does not read it.
    pub writable: bool,
}

/// Room for a chain of at most `N` buffers.
#[derive(Debug)]
pub struct Chain<const N: usize> {
    /// The first entry, until the chain is given back.
    head: Option<u64>,
    /// How many buffers it has.  What follows them is an earlier chain's.
    count: usize,
    elements: [Option<Element>; N],
}

impl<const N: usize> Chain<N> {
    /// Holds no chain.
    pub const fn new() -> Self {
        Self {
            head: None,
            count: 0,
            elements: [const { None }; N],
        }
    }

    /// Whether it holds a chain that was taken and not given back.
    #[inline]
    pub const fn is_held(&self) -> bool {
        self.head.is_some()
    }

    /// The chain's buffers in order.  Those the device writes come last.
    #[inline]
    pub fn elements(&self) -> impl Iterator<Item = &Element> {
        let held = if self.is_held() { self.count } else { 0 };
        self.elements.iter().take(held).flatten()
    }
}

impl<const N: usize> Default for Chain<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// How far a device has got in a queue of at most `N` entries, for which a walk
/// needs `W` words, one for each 64 entries.
#[derive(Clone, Debug)]
pub struct Virtqueue<const N: usize, const W: usize> {
    size: u64,
    /// The index of the next chain to take.
    taken: u64,
    /// The index of the next chain to give back.
    given: u64,
    /// How many were given back since [`Self::signal`] last answered.
    owed: u64,
    /// Whether [`EVENT_INDEX`] was agreed.
    named: bool,
}

impl<const N: usize, const W: usize> Virtqueue<N, W> {
    /// A queue that a driver which agreed to `features` has just enabled, or `None` if
    /// `size` is not a power of two up to `N`.
    pub fn new(size: u32, features: u64) -> Option<Self> {
        // The indices have 16 bits.
        const { assert!(N <= 1 << 15 && N.div_ceil(64) == W) }
        let room = usize::try_from(size).is_ok_and(|size| size <= N);
        (room && size.is_power_of_two()).then(|| Self {
            size: size.into(),
            taken: 0,
            given: 0,
            owed: 0,
            named: features & EVENT_INDEX != 0,
        })
    }

    /// Takes the next chain into `chain`, whose last one it forgets.  The answer is
    /// whether there was one.
    ///
    /// # Errors
    ///
    /// Why `Odo.Spec.Virtqueue.take` refuses it.  `chain` then holds none.
    pub fn take<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        chain: &mut Chain<N>,
    ) -> Result<bool, Refusal> {
        chain.head = None;
        if !self.waits(rings)? {
            return Ok(false);
        }
        let place = linked::odo_core_virtqueue_slot(self.size, self.taken);
        let head = open(rings.head(position(place))).into();
        chain.count = self.walk(map, rings, head, &mut chain.elements)?;
        chain.head = Some(head);
        self.taken = linked::odo_core_virtqueue_advance(self.taken);
        Ok(true)
    }

    /// Gives a chain back, after the device wrote `written` bytes to its buffers.
    /// Nothing happens if `chain` holds none.
    pub fn give(&mut self, rings: &mut impl Rings, chain: &mut Chain<N>, written: u32) {
        let Some(head) = chain.head.take() else {
            return;
        };
        let place = linked::odo_core_virtqueue_slot(self.size, self.given);
        let element = linked::odo_core_virtqueue_element(head, written.into());
        self.given = linked::odo_core_virtqueue_advance(self.given);
        self.owed = linked::odo_core_virtqueue_owe(self.owed);
        rings.put(position(place), element);
        rings.publish(low(self.given));
    }

    /// Whether to interrupt the driver for the chains given back since the last call.  A
    /// device asks after each batch, and must interrupt the driver if told to.
    #[must_use = "the driver may wait for this interrupt"]
    pub fn signal(&mut self, rings: &mut impl Rings) -> bool {
        let asked = open(rings.wish(self.named)).into();
        let named = self.named.into();
        let told = linked::odo_core_virtqueue_signal(named, asked, self.given, self.owed);
        self.owed = 0;
        told != 0
    }

    /// Asks the driver to tell the device of the next chain, and answers whether one
    /// waits already.  The device may sleep only if none does.
    ///
    /// # Errors
    ///
    /// [`Refusal::Overrun`], as for [`Self::take`].
    pub fn listen(&mut self, rings: &mut impl Rings) -> Result<bool, Refusal> {
        // Without the feature the driver always tells it.
        if self.named {
            rings.listen(low(self.taken));
        }
        self.waits(rings)
    }

    /// Whether the driver has published a chain that was not taken.
    fn waits(&self, rings: &mut impl Rings) -> Result<bool, Refusal> {
        let published = open(rings.published()).into();
        match linked::odo_core_virtqueue_waiting(self.size, published, self.taken) {
            0 => Ok(false),
            0x1_0000 => Err(Refusal::Overrun),
            _ => Ok(true),
        }
    }

    /// Walks the chain that starts at `entry`, and answers how many buffers it has.
    fn walk<const R: usize>(
        &self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        mut entry: u64,
        elements: &mut [Option<Element>; N],
    ) -> Result<usize, Refusal> {
        // A bit for each entry met.
        let mut seen = [0; W];
        let mut walk = 0;
        // No entry is met twice, so one more than the entries is always refused.
        for count in 0..=N {
            let bits = seen
                .get_mut(position(entry / 64))
                .ok_or(Refusal::EntryOutOfRange)?;
            match linked::odo_core_virtqueue_admit(entry, self.size, *bits) {
                0 => {}
                1 => return Err(Refusal::EntryOutOfRange),
                _ => return Err(Refusal::Cycle),
            }
            let element = elements.get_mut(count).ok_or(Refusal::Cycle)?;
            let [address, detail] = rings.descriptor(position(entry)).map(open);
            walk = linked::odo_core_virtqueue_check(detail, walk);
            match walk {
                0x8000_0000_0000_0000 => return Err(Refusal::Indirect),
                0x8000_0000_0000_0001 => return Err(Refusal::Order),
                0x8000_0000_0000_0002.. => return Err(Refusal::TooLong),
                _ => {}
            }
            let length = Untrusted::new(detail & 0xffff_ffff);
            let buffer = map
                .buffer(Untrusted::new(Ipa::new(address)), length)
                .map_err(|_| Refusal::OutOfBounds)?;
            *element = Some(Element {
                buffer,
                writable: walk >> 33 != 0,
            });
            *bits = linked::odo_core_virtqueue_mark(entry, *bits);
            entry = linked::odo_core_virtqueue_next(detail);
            if entry == 0x1_0000 {
                return Ok(count.saturating_add(1));
            }
        }
        Err(Refusal::Cycle)
    }
}

/// The position in the low 16 bits of a word, which is all that a place in a ring or
/// an entry of an enabled queue has.
#[inline]
fn position(word: u64) -> usize {
    usize::from(low(word))
}

/// The low 16 bits of a word.
#[inline]
const fn low(word: u64) -> u16 {
    let [low, high, ..] = word.to_le_bytes();
    u16::from_le_bytes([low, high])
}

#[cfg(test)]
mod tests {
    use super::*;
    use odo_core_memory_map::Use;

    /// Memory that answers every descriptor read alike and counts them.
    struct Same {
        published: u16,
        detail: u64,
        reads: usize,
    }

    impl Rings for Same {
        fn published(&mut self) -> Untrusted<u16> {
            Untrusted::new(self.published)
        }
        fn head(&mut self, _: usize) -> Untrusted<u16> {
            Untrusted::new(0)
        }
        fn descriptor(&mut self, _: usize) -> [Untrusted<u64>; 2] {
            self.reads += 1;
            [0x1000, self.detail].map(Untrusted::new)
        }
        fn put(&mut self, _: usize, _: u64) {
            self.published += 1;
        }
        fn publish(&mut self, _: u16) {}
        fn wish(&mut self, _: bool) -> Untrusted<u16> {
            Untrusted::new(0)
        }
        fn listen(&mut self, _: u16) {}
    }

    fn ram() -> MemoryMap<1> {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(0x1000), 0x1000).unwrap();
        map
    }

    #[test]
    fn a_queue_has_a_power_of_two_of_entries_that_fits() {
        let taken = |size| Virtqueue::<8, 1>::new(size, 0).is_some();
        assert_eq!(
            [0, 1, 3, 8, 16].map(taken),
            [false, true, false, true, false]
        );
    }

    #[test]
    fn a_chain_is_given_back_once() {
        let mut queue = Virtqueue::<8, 1>::new(8, 0).unwrap();
        let mut chain = Chain::new();
        let mut rings = Same {
            published: 1,
            detail: 0x10,
            reads: 0,
        };
        assert_eq!(queue.take(&ram(), &mut rings, &mut chain), Ok(true));
        assert_eq!(chain.elements().count(), 1);
        // The driver publishes another whenever one is given back.
        queue.give(&mut rings, &mut chain, 0);
        queue.give(&mut rings, &mut chain, 0);
        assert_eq!((rings.published, chain.elements().count()), (2, 0));
        assert_eq!(queue.take(&ram(), &mut rings, &mut chain), Ok(true));
        assert_eq!(queue.take(&ram(), &mut rings, &mut chain), Ok(false));
        assert!(!chain.is_held());
    }

    #[test]
    fn a_refused_chain_is_not_held() {
        let mut queue = Virtqueue::<8, 1>::new(8, 0).unwrap();
        let mut chain = Chain::new();
        // Entry 0 goes on at entry 0.
        let mut rings = Same {
            published: 1,
            detail: 1 << 32 | 0x10,
            reads: 0,
        };
        let answer = queue.take(&ram(), &mut rings, &mut chain);
        assert_eq!((answer, rings.reads), (Err(Refusal::Cycle), 1));
        assert_eq!(chain.elements().count(), 0);
    }
}
