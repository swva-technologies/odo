// SPDX-License-Identifier: MIT
//! A virtio console's backend: it puts what is typed for a guest in the buffers of one queue, and
//! takes what the guest writes from the other.
//!
//! It decides nothing about what the guest chose.  The queue's core takes each chain of buffers,
//! all of which then lie in the memory that the device can reach.  What a guest writes is any
//! bytes it likes, a terminal's control codes among them, and whoever shows them to a person has
//! to expect that.
//!
//! It allocates nothing, and one call moves a limited number of chains and of bytes in each, so a
//! guest that writes without end does not keep the device from its other guests.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{length, Bytes, Memory, Served, Supply};
use odo_core_memory_map::MemoryMap;
use odo_core_virtqueue::{Chain, Refusal, Rings, Virtqueue};

/// The most bytes that are taken from one chain.  Linux writes at most a page at once.
pub const LONGEST_TEXT: usize = 4096;

/// How many bytes are copied at once.
const PIECE: usize = 256;

/// The two queues of a console whose driver runs it: at most `N` entries in each, for which a walk
/// needs `W` words.
#[derive(Debug)]
pub struct Terminal<const N: usize, const W: usize> {
    /// Buffers for what the guest reads, and then what it writes.
    queues: [Option<Virtqueue<N, W>>; 2],
    chain: Chain<N>,
}

impl<const N: usize, const W: usize> Terminal<N, W> {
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

    /// Gives `out` what the guest writes, from up to `most` chains.  Past [`LONGEST_TEXT`] bytes,
    /// what is left of a chain is lost.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if the device was to write to it.  The driver is broken,
    /// and the device does nothing more until it is started again.
    pub fn send<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        mut out: impl FnMut(&[u8]),
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let [_, Some(queue)] = &mut self.queues else {
            return Ok(NOTHING);
        };
        let mut more = true;
        for _ in 0..most {
            if queue.take(map, rings, &mut self.chain)? {
                if length(&self.chain, true) > 0 {
                    return Err(None);
                }
                read(&self.chain, memory, &mut out);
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

    /// Gives the guest what was typed, in up to `most` chains and as far as the driver gave
    /// buffers.  What it has no room for goes on waiting.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if there was no room in it or something to read.
    pub fn receive<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        typed: &mut impl Supply,
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let [Some(queue), _] = &mut self.queues else {
            return Ok(NOTHING);
        };
        let mut more = true;
        for _ in 0..most {
            if typed.waiting().is_empty() {
                more = false;
                break;
            }
            if queue.take(map, rings, &mut self.chain)? {
                if length(&self.chain, false) > 0 || length(&self.chain, true) == 0 {
                    return Err(None);
                }
                let written = write(&self.chain, memory, typed.waiting());
                queue.give(rings, &mut self.chain, written);
                typed.pass(usize::try_from(written).unwrap_or(usize::MAX));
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

/// Copies bytes to a chain as far as there is room, and gives how many were written.
fn write<const N: usize>(chain: &Chain<N>, memory: &mut impl Memory, bytes: &[u8]) -> u32 {
    let mut to = Bytes::new(chain, true);
    to.write(memory, bytes);
    u32::try_from(to.passed()).unwrap_or(u32::MAX)
}

/// Gives `out` what is in a chain, a piece at a time.
fn read<const N: usize>(chain: &Chain<N>, memory: &mut impl Memory, out: &mut impl FnMut(&[u8])) {
    let size = usize::try_from(length(chain, false)).unwrap_or(usize::MAX);
    let mut left = size.min(LONGEST_TEXT);
    let mut from = Bytes::new(chain, false);
    let mut room = [0; PIECE];
    while let Some(piece) = room.get_mut(..left.min(PIECE)).filter(|p| !p.is_empty()) {
        from.read(memory, piece);
        out(piece);
        left = left.saturating_sub(PIECE);
    }
}

/// What a queue that the driver did not enable leaves to do.
const NOTHING: Served = Served {
    signal: false,
    more: false,
};
