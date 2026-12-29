// SPDX-License-Identifier: MIT
//! A device's pool and the queues in it, as the bench reaches them.

use odo_buffers::Memory;
use odo_core_memory_map::Buffer;
use odo_core_virtqueue::Rings;
use odo_monitor::Queue;
use odo_types::{Ipa, Untrusted};

use crate::hardware::{barrier, number, Window};
use crate::trace::{Kind, Of};

/// The memory that a device shares with the guest: its pool.
pub(crate) struct Pool(pub(crate) Window, pub(crate) Of);

impl Memory for Pool {
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]) {
        self.0.read(buffer.offset() + at, into);
        self.1.bytes(Kind::READ, &[buffer.offset() + at], into);
    }

    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        self.1.bytes(Kind::WRITE, &[buffer.offset() + at], from);
        self.0.write(buffer.offset() + at, from);
    }
}

/// Where in the pool the areas of the queue are, and how many entries it has.
#[derive(Clone, Copy)]
pub(crate) struct Areas {
    size: u64,
    descriptors: u64,
    available: u64,
    used: u64,
}

impl Areas {
    /// Those of a queue that lies in the pool that begins at `base` for the guest.
    pub(crate) fn new(queue: &Queue, base: Ipa) -> Self {
        let in_pool = |address: Ipa| address.raw().wrapping_sub(base.raw());
        Self {
            size: queue.size.into(),
            descriptors: in_pool(queue.descriptors),
            available: in_pool(queue.available),
            used: in_pool(queue.used),
        }
    }
}

/// The queue in the pool.
pub(crate) struct SharedRings {
    pub(crate) pool: Window,
    pub(crate) areas: Areas,
    pub(crate) of: Of,
}

impl SharedRings {
    /// Reads 16 bits, and writes them down after these words.
    fn half<const N: usize>(&self, offset: u64, kind: Kind, words: [u64; N]) -> Untrusted<u16> {
        let mut half = [0; 2];
        self.pool.read(offset, &mut half);
        let half = u16::from_le_bytes(half);
        let [first, second] = [0, 1].map(|n| words.get(n).copied().unwrap_or(half.into()));
        self.of
            .note(kind, [first, second].get(..=N).unwrap_or_default());
        Untrusted::new(half)
    }
}

impl Rings for SharedRings {
    fn published(&mut self) -> Untrusted<u16> {
        let index = self.half(self.areas.available + 2, Kind::PUBLISHED, []);
        barrier();
        index
    }

    fn head(&mut self, place: usize) -> Untrusted<u16> {
        let place = number(place);
        self.half(self.areas.available + 4 + 2 * place, Kind::HEAD, [place])
    }

    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        let place = self.areas.descriptors + 16 * number(entry);
        let words = [0, 8].map(|word| {
            let mut bytes = [0; 8];
            self.pool.read(place + word, &mut bytes);
            u64::from_le_bytes(bytes)
        });
        self.of
            .note(Kind::DESCRIPTOR, &[number(entry), words[0], words[1]]);
        words.map(Untrusted::new)
    }

    fn put(&mut self, place: usize, element: u64) {
        self.of.note(Kind::PUT, &[number(place), element]);
        let place = self.areas.used + 4 + 8 * number(place);
        self.pool.write(place, &element.to_le_bytes());
    }

    fn publish(&mut self, index: u16) {
        self.of.note(Kind::PUBLISH, &[index.into()]);
        barrier();
        self.pool.write(self.areas.used + 2, &index.to_le_bytes());
    }

    fn wish(&mut self, named: bool) -> Untrusted<u16> {
        let place = if named { 4 + 2 * self.areas.size } else { 0 };
        barrier();
        self.half(self.areas.available + place, Kind::WISH, [named.into()])
    }

    fn listen(&mut self, index: u16) {
        self.of.note(Kind::LISTEN, &[index.into()]);
        let place = self.areas.used + 4 + 8 * self.areas.size;
        self.pool.write(place, &index.to_le_bytes());
        barrier();
    }
}
