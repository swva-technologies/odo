// SPDX-License-Identifier: MIT
//! A virtio disk's backend: it takes a guest's requests from the disk's one queue, does them
//! on a [`Store`] and gives them back.
//!
//! It decides nothing about what the guest chose.  The queue's core takes each chain of
//! buffers, all of which then lie in the memory that the disk can reach, and
//! `odo-core-virtio-device` says what a request asks for and refuses every sector that the
//! disk does not have.  What is left is to copy bytes between the two.
//!
//! **The memory is hostile.**  Each byte of a request is read once, and nothing that was read
//! is read again.  A guest that changes its data while the disk copies it gets either.
//!
//! It allocates nothing, and one call does a limited number of requests, so a guest that asks
//! without end does not keep the disk from its other guests.

#![no_std]
#![forbid(unsafe_code)]

use odo_core_memory_map::{Buffer, MemoryMap};
use odo_core_virtio_device::{block, Block, BLOCK_HEADER};
use odo_core_virtqueue::{Chain, Element, Refusal, Rings, Virtqueue};
use odo_types::Untrusted;

/// The bytes in a sector.
pub const SECTOR: usize = 512;

/// The bytes in a disk's name.
pub const NAME: usize = 20;

/// The memory that the disk shares with its guest.
///
/// The buffer lies in one region of the map that [`Disk::serve`] was given, and the bytes
/// asked for lie in the buffer.
pub trait Memory {
    /// Copies bytes from `at` in a buffer, reading each once.
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]);

    /// Copies bytes to `at` in a buffer.
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]);
}

/// The store could not do what it was asked to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed;

/// Where the disk's sectors are.  Every sector it is asked for is below its capacity.
pub trait Store {
    /// How many sectors there are.  It never changes.
    fn capacity(&self) -> u64;

    /// The disk's name, with zeros after it.
    fn name(&self) -> [u8; NAME];

    /// Reads a sector.
    ///
    /// # Errors
    ///
    /// If it cannot.
    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed>;

    /// Writes a sector.  It need not last until [`Self::flush`].
    ///
    /// # Errors
    ///
    /// If it cannot.
    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed>;

    /// Makes every write that was done last.
    ///
    /// # Errors
    ///
    /// If it cannot.
    fn flush(&mut self) -> Result<(), Failed>;
}

/// What [`Disk::serve`] leaves to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Served {
    /// The driver must be interrupted.
    pub signal: bool,
    /// There may be more requests, and nobody will say so: call again.
    pub more: bool,
}

/// A disk whose queue has at most `N` entries, for which a walk needs `W` words.
#[derive(Debug)]
pub struct Disk<const N: usize, const W: usize> {
    queue: Virtqueue<N, W>,
    chain: Chain<N>,
}

impl<const N: usize, const W: usize> Disk<N, W> {
    /// A disk whose driver agreed to `features` and enabled a queue of `size` entries, or
    /// `None` if the queue is too long.
    #[must_use]
    pub fn start(size: u32, features: u64) -> Option<Self> {
        Some(Self {
            queue: Virtqueue::new(size, features)?,
            chain: Chain::new(),
        })
    }

    /// Does the requests that wait, up to `most` of them.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if a request had no room for a header or a status.
    /// The driver is broken, and the disk does nothing more until it is started again.
    pub fn serve<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        store: &mut impl Store,
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let mut more = true;
        for _ in 0..most {
            if self.queue.take(map, rings, &mut self.chain)? {
                let written = answer(&self.chain, memory, store).ok_or(None)?;
                self.queue.give(rings, &mut self.chain, written);
            } else {
                more = self.queue.listen(rings)?;
                if !more {
                    break;
                }
            }
        }
        Ok(Served {
            signal: self.queue.signal(rings),
            more,
        })
    }
}

/// Does one request, and gives how many bytes at the start of the buffers it writes were
/// written, or `None` if the driver is broken.
fn answer<const N: usize>(
    chain: &Chain<N>,
    memory: &mut impl Memory,
    store: &mut impl Store,
) -> Option<u32> {
    const DONE: u8 = 0;
    const FAILED: u8 = 1;
    const UNSUPPORTED: u8 = 2;
    let [readable, writable] = [false, true].map(|side| {
        let lengths = chain.elements().filter(|element| element.writable == side);
        // The queue's core refuses a chain of more than 2^32 bytes.
        lengths.fold(0_u64, |sum, element| {
            sum.saturating_add(element.buffer.length())
        })
    });
    let mut from = Bytes::new(chain, false);
    let mut header = [0; 16];
    from.read(memory, &mut header);
    let (words, _) = header.as_chunks::<8>();
    let [kind, sector] = words else {
        return None;
    };
    let header = [kind, sector].map(|word| Untrusted::new(u64::from_le_bytes(*word)));

    let room = writable.checked_sub(1)?;
    let mut to = Bytes::new(chain, true);
    let mut data = [0; SECTOR];
    let sectors = |bytes: u64| 0..bytes / 512;
    let asked = block(store.capacity(), header, readable, writable);
    let done = match asked {
        Block::Refuse => return None,
        Block::Read(first) => sectors(room).try_for_each(|n| {
            store.read(first.saturating_add(n), &mut data)?;
            to.write(memory, &data);
            Ok(())
        }),
        Block::Write(first) => sectors(readable.saturating_sub(BLOCK_HEADER)).try_for_each(|n| {
            from.read(memory, &mut data);
            store.write(first.saturating_add(n), &data)
        }),
        Block::Flush => store.flush(),
        Block::Name => {
            to.write(memory, &store.name());
            Ok(())
        }
        Block::Failed | Block::Unsupported => Err(Failed),
    };
    let status = match done {
        Ok(()) => DONE,
        Err(Failed) if asked == Block::Unsupported => UNSUPPORTED,
        Err(Failed) => FAILED,
    };
    // The driver may trust only as many bytes as were written without a gap.
    let whole = to.passed == room;
    to.skip(room.saturating_sub(to.passed));
    to.write(memory, &[status]);
    Some(if whole {
        u32::try_from(writable).unwrap_or(u32::MAX)
    } else {
        0
    })
}

/// The buffers of a chain that the device reads, or those that it writes, as one run of bytes
/// that is passed over once.
struct Bytes<'a, I> {
    rest: I,
    current: Option<&'a Element>,
    /// How far it is in the current buffer.
    at: u64,
    /// How many bytes it has passed in all.
    passed: u64,
}

impl<'a> Bytes<'a, core::iter::Empty<&'a Element>> {
    /// The start of one side of a chain.
    fn new<const N: usize>(
        chain: &'a Chain<N>,
        writable: bool,
    ) -> Bytes<'a, impl Iterator<Item = &'a Element>> {
        Bytes {
            rest: chain
                .elements()
                .filter(move |element| element.writable == writable),
            current: None,
            at: 0,
            passed: 0,
        }
    }
}

impl<'a, I: Iterator<Item = &'a Element>> Bytes<'a, I> {
    /// Passes the next bytes, at most `most` and all in one buffer: the buffer, where they
    /// begin and how many they are.  There are none only at the end.
    fn next(&mut self, most: u64) -> Option<(&'a Buffer, u64, u64)> {
        loop {
            if let Some(element) = self.current {
                let left = element.buffer.length().saturating_sub(self.at);
                let count = left.min(most);
                if count > 0 {
                    let at = self.at;
                    self.at = at.saturating_add(count);
                    self.passed = self.passed.saturating_add(count);
                    return Some((&element.buffer, at, count));
                }
            }
            self.current = Some(self.rest.next()?);
            self.at = 0;
        }
    }

    /// Passes bytes without a look at them.
    fn skip(&mut self, mut count: u64) {
        while count > 0 {
            let Some((_, _, passed)) = self.next(count) else {
                return;
            };
            count = count.saturating_sub(passed);
        }
    }

    /// Reads the next bytes.  What is past the end is left as it was.
    fn read(&mut self, memory: &mut impl Memory, mut into: &mut [u8]) {
        while !into.is_empty() {
            let Some((buffer, at, count)) = self.next(length(into)) else {
                return;
            };
            let Some((now, rest)) = into.split_at_mut_checked(position(count)) else {
                return;
            };
            memory.read(buffer, at, now);
            into = rest;
        }
    }

    /// Writes the next bytes, as far as there is room.
    fn write(&mut self, memory: &mut impl Memory, mut from: &[u8]) {
        while !from.is_empty() {
            let Some((buffer, at, count)) = self.next(length(from)) else {
                return;
            };
            let Some((now, rest)) = from.split_at_checked(position(count)) else {
                return;
            };
            memory.write(buffer, at, now);
            from = rest;
        }
    }
}

/// A slice's length.
fn length(bytes: &[u8]) -> u64 {
    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
}

/// A count of bytes that is no more than a slice's length.
fn position(count: u64) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}
