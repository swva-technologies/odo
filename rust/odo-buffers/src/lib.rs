// SPDX-License-Identifier: MIT
//! What every backend of a virtio device does with the buffers of a request: it passes over
//! them once, as one run of bytes.
//!
//! The queue's core gave each buffer, so all of them lie in the memory that the device can
//! reach.  **That memory is hostile**: a guest can change it at any time, so no byte is read
//! twice.

#![no_std]
#![forbid(unsafe_code)]

use odo_core_memory_map::Buffer;
use odo_core_virtqueue::{Chain, Element};

/// The memory that a device shares with its guest.
///
/// The buffer lies in one region of the map that the queue was served with, and the bytes
/// asked for lie in the buffer.
pub trait Memory {
    /// Copies bytes from `at` in a buffer, reading each once.
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]);

    /// Copies bytes to `at` in a buffer.
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]);
}

/// Bytes that wait for a guest, in the order it gets them.
pub trait Supply {
    /// The next of them.  There may be more after them, and there are some if any wait.
    fn waiting(&self) -> &[u8];

    /// Forgets as many of those, which the guest got.
    fn pass(&mut self, count: usize);
}

/// What a backend leaves to do when it has served a queue.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Served {
    /// The driver must be interrupted.
    pub signal: bool,
    /// There may be more to do, and nobody will say so: call again.
    pub more: bool,
}

/// How many bytes are in the buffers of a chain that the device writes, or in the others.
#[must_use]
pub fn length<const N: usize>(chain: &Chain<N>, writable: bool) -> u64 {
    let elements = chain
        .elements()
        .filter(|element| element.writable == writable);
    // The queue's core refuses a chain of more than 2^32 bytes.
    elements.fold(0, |sum, element| {
        sum.saturating_add(element.buffer.length())
    })
}

/// The buffers of a chain that the device reads, or those that it writes, as one run of bytes
/// that is passed over once.
#[derive(Debug)]
pub struct Bytes<'a, I> {
    rest: I,
    current: Option<&'a Element>,
    /// How far it is in the current buffer.
    at: u64,
    /// How many bytes it has passed in all.
    passed: u64,
}

impl<'a> Bytes<'a, core::iter::Empty<&'a Element>> {
    /// The start of one side of a chain: the buffers that the device writes, or the others.
    #[must_use]
    pub fn new<const N: usize>(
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

    /// How many bytes it has passed.
    #[must_use]
    pub const fn passed(&self) -> u64 {
        self.passed
    }

    /// Passes bytes without a look at them.
    pub fn skip(&mut self, mut count: u64) {
        while count > 0 {
            let Some((_, _, passed)) = self.next(count) else {
                return;
            };
            count = count.saturating_sub(passed);
        }
    }

    /// Reads the next bytes.  What is past the end is left as it was.
    pub fn read(&mut self, memory: &mut impl Memory, mut into: &mut [u8]) {
        while !into.is_empty() {
            let Some((buffer, at, count)) = self.next(size(into)) else {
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
    pub fn write(&mut self, memory: &mut impl Memory, mut from: &[u8]) {
        while !from.is_empty() {
            let Some((buffer, at, count)) = self.next(size(from)) else {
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
fn size(bytes: &[u8]) -> u64 {
    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
}

/// A count of bytes that is no more than a slice's length.
fn position(count: u64) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}
