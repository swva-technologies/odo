// SPDX-License-Identifier: MIT
//! A virtio entropy device's backend: it fills the buffers that a guest gives it with random
//! bytes.
//!
//! The bytes are not made here.  They come from a [`Supply`], whose hardware makes them slowly for
//! all guests, so each guest has an [`Allowance`] and gets no more than that
//! (`Odo.Spec.Allowance.run_bounded`).  One that asks for more waits, and the others do not.
//!
//! **Each byte is given once.**  The supply forgets what one guest got before another is served,
//! so no guest learns what another's random numbers are.
//!
//! **A buffer is full before the driver gets it back.**  A device may give back one with fewer
//! bytes, but the driver of Ubuntu 24.04's kernel then waits for ever (seen with 6.8.0-151): when it
//! has used a part of such a buffer it counts the rest wrongly and asks for no more.  So a buffer
//! that gets its bytes slowly is kept until it has all.
//!
//! It allocates nothing, and one call writes a limited number of pieces.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{length, Bytes, Memory, Served, Supply};
use odo_core_allowance::Allowance;
use odo_core_memory_map::MemoryMap;
use odo_core_virtqueue::{Chain, Refusal, Rings, Virtqueue};

/// The queue of a device whose driver runs it: at most `N` entries, for which a walk needs `W`
/// words.
#[derive(Debug)]
pub struct Entropy<const N: usize, const W: usize> {
    queue: Virtqueue<N, W>,
    /// What is being filled, if it holds something.
    chain: Chain<N>,
    /// How many bytes that has.
    filled: u64,
}

impl<const N: usize, const W: usize> Entropy<N, W> {
    /// The queue of a driver that agreed to `features` and enabled one of this size, or `None` if
    /// it is too long.
    #[must_use]
    pub fn start(size: u32, features: u64) -> Option<Self> {
        Some(Self {
            queue: Virtqueue::new(size, features)?,
            chain: Chain::new(),
            filled: 0,
        })
    }

    /// Writes bytes to the guest's buffers in up to `most` pieces, each as long as what the supply
    /// shows, what the guest may have and what the buffers of one chain still take.  A chain is
    /// given back when it is full.
    ///
    /// If it stops because the guest had its share, it says in how many ticks there is a byte more.
    /// Nobody tells the device then, so call it again at that time or later.  If it stops because
    /// the supply is empty, call it when that is not.
    ///
    /// The allowance is the caller's to keep: a guest that starts its device again has no new one.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if there was no room in it or something to read.  The
    /// driver is broken, and the device does nothing more until it is started again.
    pub fn fill<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        supply: &mut impl Supply,
        (allowance, now): (&mut Allowance, u64),
        most: usize,
    ) -> Result<(Served, Option<u64>), Option<Refusal>> {
        let mut more = true;
        let mut wait = None;
        for _ in 0..most {
            if !self.chain.is_held() {
                if !self.queue.take(map, rings, &mut self.chain)? {
                    more = self.queue.listen(rings)?;
                    if more {
                        continue;
                    }
                    break;
                }
                self.filled = 0;
            }
            let room = length(&self.chain, true);
            if length(&self.chain, false) > 0 || room == 0 {
                return Err(None);
            }
            let delay = allowance.delay(now);
            let bytes = supply.waiting();
            if delay > 0 || bytes.is_empty() {
                wait = (delay > 0).then_some(delay);
                more = false;
                break;
            }
            let there = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            let left = room.saturating_sub(self.filled);
            let count = allowance.take(now, left.min(there));
            let count = usize::try_from(count).unwrap_or(usize::MAX);
            let bytes = bytes.get(..count).unwrap_or_default();
            self.filled = write(&self.chain, memory, self.filled, bytes);
            supply.pass(count);
            if self.filled >= room {
                let written = u32::try_from(room).unwrap_or(u32::MAX);
                self.queue.give(rings, &mut self.chain, written);
            }
        }
        let served = Served {
            signal: self.queue.signal(rings),
            more,
        };
        Ok((served, wait))
    }
}

/// Copies bytes to a chain that has room for them after `filled` others, and gives how many it has
/// then.
fn write<const N: usize>(
    chain: &Chain<N>,
    memory: &mut impl Memory,
    filled: u64,
    bytes: &[u8],
) -> u64 {
    let mut to = Bytes::new(chain, true);
    to.skip(filled);
    to.write(memory, bytes);
    to.passed()
}
