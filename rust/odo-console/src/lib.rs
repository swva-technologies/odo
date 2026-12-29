// SPDX-License-Identifier: MIT
//! The console: one terminal for every machine that has one, and what Odo says there.
//!
//! The proved core of `odo-core-multiplexer` says who hears what is typed and what the terminal is sent, and
//! nothing here sends it anything but through that.  What is left is Odo's own rows: which digits choose a
//! machine, which one was chosen, and how many rows of the others were not shown meanwhile.  They go the way of
//! every other text, as those of stream 0.
//!
//! It allocates nothing.

#![no_std]
#![forbid(unsafe_code)]

use odo_core_multiplexer::{Screen, MACHINES};
use odo_types::VmId;

/// The terminal and the person at it.
#[derive(Clone, Debug)]
pub struct Console {
    screen: Screen,
    machines: usize,
    /// How many rows each machine wrote that were not shown, and that nobody was told of.
    missed: [u32; MACHINES],
}

impl Console {
    /// A terminal for this many machines, or `None` if they are more than there are digits.
    #[must_use]
    pub fn new(machines: usize) -> Option<Self> {
        Some(Self {
            screen: Screen::new(machines)?,
            machines,
            missed: [0; MACHINES],
        })
    }

    /// Says how a machine is chosen.  For the beginning, and whenever nobody is chosen again.
    pub fn greet(&mut self, mut send: impl FnMut(&[u8])) {
        self.say(
            b"Press the digit of a machine to type to it, up to ",
            &mut send,
        );
        self.say_number(u32::try_from(self.machines).unwrap_or(u32::MAX), &mut send);
        self.say(b".\n", &mut send);
    }

    /// A machine writes this.
    pub fn write(&mut self, from: VmId, text: &[u8], mut send: impl FnMut(&[u8])) {
        let mut unseen = 0;
        for &byte in text {
            unseen += u32::from(self.screen.write(Some(from), byte, &mut send));
        }
        self.miss(from, unseen);
    }

    /// A machine ended, and what it began goes no further.
    pub fn end(&mut self, from: VmId, send: impl FnMut(&[u8])) {
        let unseen = self.screen.end(Some(from), send);
        self.miss(from, unseen.into());
    }

    /// Counts rows of a machine that were not shown.
    fn miss(&mut self, from: VmId, rows: u32) {
        if let Some(missed) = missed(&mut self.missed, from) {
            *missed = missed.saturating_add(rows);
        }
    }

    /// Somebody types this byte.  Gives the machine that hears it, if one does.
    pub fn take(&mut self, byte: u8, mut send: impl FnMut(&[u8])) -> Option<VmId> {
        let before = self.screen.focus();
        let heard = self.screen.take(byte, &mut send);
        match self.screen.focus() {
            after if after == before => {}
            None => {
                self.say_missed(&mut send);
                self.greet(send);
            }
            Some(chosen) => {
                if let Some(missed) = missed(&mut self.missed, chosen) {
                    *missed = 0;
                }
                self.say(b"You type to machine ", &mut send);
                self.say_number(chosen.raw().saturating_add(1), &mut send);
                self.say(b".  Control and ] bring you back.\n", &mut send);
            }
        }
        heard
    }

    /// Says how much was not shown, and forgets it.
    fn say_missed(&mut self, send: &mut impl FnMut(&[u8])) {
        for (number, count) in (1..).zip(core::mem::take(&mut self.missed)) {
            if count != 0 {
                self.say(b"Machine ", send);
                self.say_number(number, send);
                self.say(b" wrote rows that were not shown: ", send);
                self.say_number(count, send);
                self.say(b".\n", send);
            }
        }
    }

    /// Odo writes this.
    fn say(&mut self, text: &[u8], send: &mut impl FnMut(&[u8])) {
        for &byte in text {
            self.screen.write(None, byte, &mut *send);
        }
    }

    /// Odo writes a number.
    fn say_number(&mut self, number: u32, send: &mut impl FnMut(&[u8])) {
        let mut begun = false;
        for place in (0..10).rev() {
            let digit = number / 10_u32.pow(place) % 10;
            begun |= digit != 0 || place == 0;
            if begun {
                let digit = u8::try_from(digit).unwrap_or(0);
                self.say(&[b'0'.saturating_add(digit)], send);
            }
        }
    }
}

/// A machine's count.
fn missed(counts: &mut [u32; MACHINES], machine: VmId) -> Option<&mut u32> {
    counts.get_mut(usize::try_from(machine.raw()).ok()?)
}
