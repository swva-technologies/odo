// SPDX-License-Identifier: MIT
//! The switch between machines: it keeps each frame for the machines it may reach, until they
//! take it.
//!
//! Which those are is the core's to say, `odo-core-switch`: only the machines that frames may flow
//! to from the sender, and nothing at all if the sender gives another's address as its own.
//! What is left is to keep copies.
//!
//! Each machine has an [`Inbox`] of its own with a fixed number of places.  A frame that finds it
//! full is lost, as in any switch, and **the sender is not told**: that would let two machines
//! talk that may only talk one way.
//!
//! It allocates nothing.

#![no_std]
#![forbid(unsafe_code)]

use odo_types::Untrusted;

pub use odo_core_switch::{Port, Ports};

/// A frame, or what an earlier one left in its place.
#[derive(Clone, Copy, Debug)]
struct Frame<const L: usize> {
    length: usize,
    bytes: [u8; L],
}

/// The frames that wait for one machine: at most `F`, each of at most `L` bytes.
#[derive(Clone, Debug)]
pub struct Inbox<const F: usize, const L: usize> {
    frames: [Frame<L>; F],
    first: usize,
    count: usize,
}

impl<const F: usize, const L: usize> Inbox<F, L> {
    /// One in which nothing waits.
    const EMPTY: Self = Self {
        frames: [Frame {
            length: 0,
            bytes: [0; L],
        }; F],
        first: 0,
        count: 0,
    };

    /// The frame that came first of those that wait.
    #[must_use]
    pub fn first(&self) -> Option<&[u8]> {
        if self.count == 0 {
            return None;
        }
        let frame = self.frames.get(self.first)?;
        frame.bytes.get(..frame.length)
    }

    /// Forgets that frame.
    pub fn pass(&mut self) {
        if let Some(rest) = self.count.checked_sub(1) {
            self.count = rest;
            self.first = self.first.saturating_add(1).checked_rem(F).unwrap_or(0);
        }
    }

    /// Forgets every frame.
    pub fn clear(&mut self) {
        self.count = 0;
    }

    /// Keeps a frame, if there is room for it.
    fn put(&mut self, content: &[u8]) {
        if self.count >= F {
            return;
        }
        let place = self.first.saturating_add(self.count).checked_rem(F);
        let Some(frame) = place.and_then(|place| self.frames.get_mut(place)) else {
            return;
        };
        let Some(bytes) = frame.bytes.get_mut(..content.len()) else {
            return;
        };
        bytes.copy_from_slice(content);
        frame.length = content.len();
        self.count = self.count.saturating_add(1);
    }
}

/// A switch between `P` machines.
#[derive(Clone, Debug)]
pub struct Switch<const P: usize, const F: usize, const L: usize> {
    ports: odo_core_switch::Switch<P>,
    inboxes: [Inbox<F, L>; P],
}

impl<const P: usize, const F: usize, const L: usize> Switch<P, F, L> {
    /// A switch with these ports, or `None` if one's address is a group's, or two have the same.
    #[must_use]
    pub const fn new(ports: [Port; P]) -> Option<Self> {
        match odo_core_switch::Switch::new(ports) {
            Some(ports) => Some(Self {
                ports,
                inboxes: [const { Inbox::EMPTY }; P],
            }),
            None => None,
        }
    }

    /// Keeps a frame that came in at port `from` for each machine that it may reach and that has
    /// room.  It says which it may reach, room or not, for whoever wakes them.
    pub fn send(&mut self, from: usize, frame: &[u8]) -> Ports {
        let [destination, source, ..] = frame.as_chunks().0 else {
            return Ports::default();
        };
        let receivers = self
            .ports
            .receivers(from, Untrusted::new([*destination, *source]));
        for (port, inbox) in self.inboxes.iter_mut().enumerate() {
            if receivers.has(port) {
                inbox.put(frame);
            }
        }
        receivers
    }

    /// What waits for the machine at a port, or `None` if there is no such port.
    pub fn inbox(&mut self, port: usize) -> Option<&mut Inbox<F, L>> {
        self.inboxes.get_mut(port)
    }
}
