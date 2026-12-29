// SPDX-License-Identifier: MIT
//! A queue of a virtio device, as the bench's honest guests use it.

#![allow(unsafe_code)]

use crate::driver::{
    areas, offered, peek, peek_half, poke, poke_half, starting, Device, DEVICES, NOTIFY, STATUS,
};
use crate::kernel::{load, store};

/// The entries in each of its queues.
pub(crate) const SIZE: u16 = 8;
/// Where a queue's buffers begin in the pool, and how far apart they are.
pub(crate) const BUFFERS: u64 = 0x1_0000;
pub(crate) const APART: u64 = 0x1000;
/// The bytes in each that it receives.
pub(crate) const ROOM: u64 = 0x800;

/// A queue that this guest uses.
pub(crate) struct Line {
    pub(crate) device: &'static Device,
    queue: u32,
    published: u16,
    seen: u16,
}

impl Line {
    /// Starts a device, and gives one of its queues, or the status that it has instead.
    pub(crate) fn start(number: usize, queue: u32) -> Result<Self, u32> {
        let Some(device) = DEVICES.get(number) else {
            return Err(0);
        };
        // It looks at the used ring all the time, so it asks for no interrupt.
        let features = offered(device) & !(1 << 29);
        for word in 0..u64::from(device.queues) * 0x4000 / 8 {
            poke(device.pool + 8 * word, 0);
        }
        starting(device, SIZE.into(), features, |register, value| {
            store(device.registers + register, value);
        });
        let status = load(device.registers + STATUS);
        if status != 15 {
            return Err(status);
        }
        Ok(Self {
            device,
            queue,
            published: 0,
            seen: 0,
        })
    }

    pub(crate) fn area(&self, which: usize) -> u64 {
        let areas = areas(self.device.pool, self.queue.into());
        areas.get(which).copied().unwrap_or(0)
    }

    /// The device may have the chain that begins at this entry.
    pub(crate) fn publish(&mut self, head: u16) {
        let ring = self.area(1);
        poke_half(ring + 4 + 2 * u64::from(self.published % SIZE), head);
        self.published = self.published.wrapping_add(1);
        poke_half(ring + 2, self.published);
        store(self.device.registers + NOTIFY, self.queue);
    }

    /// The next chain that came back, and how many bytes are in it.
    pub(crate) fn used(&mut self) -> Option<(u16, u64)> {
        let ring = self.area(2);
        if peek_half(ring + 2) == self.seen {
            return None;
        }
        let element = peek((ring + 8 * u64::from(self.seen % SIZE) + 4) & !7);
        let after = peek(ring + 8 * u64::from(self.seen % SIZE) + 8);
        // An element begins in the middle of a word.
        let element = element >> 32 | after << 32;
        self.seen = self.seen.wrapping_add(1);
        let head = u16::try_from(element & 0xffff_ffff).unwrap_or(u16::MAX);
        Some((head, element >> 32))
    }

    /// Writes a descriptor.
    pub(crate) fn describe(&self, entry: u64, address: u64, length: u64, flags: u64) {
        let place = self.area(0) + 16 * entry;
        poke(place, address);
        poke(place + 8, length | flags << 32 | (entry + 1) << 48);
    }

    /// The next queue of the same device.
    pub(crate) const fn next(&self) -> Self {
        Self {
            device: self.device,
            queue: self.queue + 1,
            published: 0,
            seen: 0,
        }
    }

    /// Sends these words, in one buffer behind those of the queue before, if the last ones left.
    pub(crate) fn send(&mut self, words: &[u64], length: u64) {
        while self.used().is_some() {}
        if self.seen != self.published {
            return;
        }
        let at = self.buffer(SIZE);
        for (n, word) in (0..).zip(words) {
            poke(at + 8 * n, *word);
        }
        self.describe(0, at, length, 0);
        self.publish(0);
    }

    /// Sends some bytes, once the last ones left.
    pub(crate) fn send_bytes(&mut self, bytes: &[u8]) {
        let at = self.buffer(SIZE);
        for piece in bytes.chunks(256) {
            for (n, byte) in (0..).zip(piece) {
                run!("strb {:w}, [{}]", in(reg) *byte, in(reg) at + n);
            }
            self.describe(0, at, u64::try_from(piece.len()).unwrap_or(0), 0);
            self.publish(0);
            while self.used().is_none() {}
        }
    }

    /// A byte of a buffer that came back.
    pub(crate) fn byte(&self, entry: u16, n: u64) -> u8 {
        let place = self.buffer(entry) + n;
        let [byte, ..] = (peek(place & !7) >> (8 * (place % 8))).to_le_bytes();
        byte
    }

    /// Gives the device buffers to write in, one for each entry.
    pub(crate) fn receive(&mut self) {
        for entry in 0..SIZE {
            let at = self.buffer(entry);
            self.describe(entry.into(), at, ROOM, 2);
            self.publish(entry);
        }
    }

    pub(crate) fn buffer(&self, entry: u16) -> u64 {
        self.device.pool + BUFFERS + APART * u64::from(entry)
    }
}
