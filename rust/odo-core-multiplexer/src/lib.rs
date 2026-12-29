// SPDX-License-Identifier: MIT
//! Rust face of the proved core that lets several machines share one terminal,
//! `Odo.Core.Multiplexer`.
//!
//! A [`Screen`] is a terminal, the person at it and the streams of text that it shows: Odo's and those of up to
//! [`MACHINES`] machines.  Its steps are those of `Odo.Spec.Multiplexer.Screen`.
//! `typed_reaches_chosen_only`, `back_reaches_nobody` and `heard_whatever_is_written` say who hears what is
//! typed, `sent_safe` that the terminal is sent no order, and `sent_rows` that each of its rows says
//! whose it is, and truly.

#![no_std]

use odo_types::VmId;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The most machines: a digit chooses each.
pub const MACHINES: usize = 9;

/// The most characters of a stream in one row.
pub const WIDTH: usize = 76;

/// Who writes, or hears what is typed: a machine by its number from 0, or Odo itself if there is none.
pub type Listener = Option<VmId>;

/// The end of a row, as a terminal has it.
const ENDING: &[u8] = b"\r\n";

/// What is kept for a stream.
#[derive(Clone, Copy, Debug)]
struct Stream {
    /// Where it is in an escape sequence.
    escape: u64,
    /// Its last row, which did not end.
    text: [u8; WIDTH],
    length: usize,
    /// The row goes on from one that was full.
    goes_on: bool,
}

impl Stream {
    const NEW: Self = Self {
        escape: 0,
        text: [0; WIDTH],
        length: 0,
        goes_on: false,
    };

    fn text(&self) -> &[u8] {
        self.text.get(..self.length).unwrap_or_default()
    }

    /// Whether there was room for one more character.
    fn add(&mut self, character: u8) -> bool {
        let place = self.text.get_mut(self.length);
        let fits = place.is_some();
        if let Some(place) = place {
            *place = character;
            self.length = self.length.saturating_add(1);
        }
        fits
    }

    /// Sends what the row begins with: whose it is.
    fn mark(&self, digit: u8, send: &mut impl FnMut(&[u8])) {
        send(&[digit, if self.goes_on { b'+' } else { b'|' }, b' ']);
    }

    /// Sends what there is of the row, if there is anything.
    fn begun(&self, digit: u8, send: &mut impl FnMut(&[u8])) {
        if self.length != 0 {
            self.mark(digit, send);
            send(self.text());
        }
    }
}

/// One terminal that machines share.
#[derive(Clone, Debug)]
pub struct Screen {
    /// The stream that hears: 0 for Odo, and a machine's is one more than its number.
    focus: u8,
    /// How many machines there are.
    machines: u8,
    streams: [Stream; MACHINES + 1],
}

impl Screen {
    /// A terminal for this many machines, at which Odo hears, or `None` if there are more than [`MACHINES`].
    #[must_use]
    pub fn new(machines: usize) -> Option<Self> {
        Some(Self {
            focus: 0,
            machines: u8::try_from(machines)
                .ok()
                .filter(|_| machines <= MACHINES)?,
            streams: [Stream::NEW; MACHINES + 1],
        })
    }

    /// Who hears what is typed.
    #[must_use]
    pub fn focus(&self) -> Listener {
        listener(self.focus)
    }

    /// Somebody writes a byte.  `send` gets what the terminal is to be sent.  A machine that there is not writes
    /// nothing.  Whether that ended a row that is not shown.
    pub fn write(&mut self, from: Listener, byte: u8, mut send: impl FnMut(&[u8])) -> bool {
        let Some(number) = self.stream(from) else {
            return false;
        };
        let Some(stream) = self.streams.get_mut(usize::from(number)) else {
            return false;
        };
        let [escape, shown, character, ..] =
            linked::odo_core_multiplexer_clean(stream.escape, byte.into()).to_le_bytes();
        stream.escape = escape.into();
        match shown {
            0 => false,
            1 => {
                let full = !self.add(number, character, &mut send);
                let unseen = full && self.finish(number, true, &mut send);
                if full {
                    self.add(number, character, &mut send);
                }
                unseen
            }
            _ => self.finish(number, false, &mut send),
        }
    }

    /// Somebody writes no more of what they began: their row ends, if there is one, and so does an escape sequence.
    /// Whether that ended a row that is not shown.
    pub fn end(&mut self, from: Listener, send: impl FnMut(&[u8])) -> bool {
        let stream = self
            .stream(from)
            .and_then(|number| self.streams.get(usize::from(number)));
        stream.is_some_and(|stream| stream.length != 0 || stream.escape != 0)
            && self.write(from, b'\n', send)
    }

    /// Somebody types a byte.  Gives the machine that hears it, if one does.  `send` gets what the terminal is
    /// to be sent.
    pub fn take(&mut self, byte: u8, mut send: impl FnMut(&[u8])) -> Option<VmId> {
        let [focus, to, ..] =
            linked::odo_core_multiplexer_hear(self.focus.into(), self.machines.into(), byte.into())
                .to_le_bytes();
        if focus != self.focus {
            self.close(&mut send);
            self.focus = focus;
            self.show_last(&mut send);
        }
        listener(to)
    }

    /// The stream of somebody that there is.
    fn stream(&self, from: Listener) -> Option<u8> {
        let Some(machine) = from else {
            return Some(0);
        };
        let number = u8::try_from(machine.raw()).ok()?;
        (number < self.machines).then(|| number.saturating_add(1))
    }

    /// Where a stream's rows go: 0 to the terminal when they are whole, 1 to its bottom as they are written,
    /// 2 above that when they are whole, and 3 nowhere.
    fn place(&self, stream: u8) -> u64 {
        linked::odo_core_multiplexer_place(self.focus.into(), stream.into())
    }

    /// The chosen machine's stream, if one is chosen.
    fn chosen(&self) -> Option<&Stream> {
        self.streams
            .get(usize::from(self.focus))
            .filter(|_| self.focus != 0)
    }

    /// Ends the row at the bottom, if there is one.
    fn close(&self, send: &mut impl FnMut(&[u8])) {
        if self.chosen().is_some_and(|stream| stream.length != 0) {
            send(ENDING);
        }
    }

    /// Shows what the chosen machine began.
    fn show_last(&self, send: &mut impl FnMut(&[u8])) {
        if let Some(stream) = self.chosen() {
            stream.begun(digit(self.focus), send);
        }
    }

    /// One more character in a stream's row.  Whether there was room.
    fn add(&mut self, number: u8, character: u8, send: &mut impl FnMut(&[u8])) -> bool {
        let shown = self.place(number) == 1;
        let Some(stream) = self.streams.get_mut(usize::from(number)) else {
            return true;
        };
        let first = stream.length == 0;
        if !stream.add(character) {
            return false;
        }
        if shown {
            if first {
                stream.mark(digit(number), send);
            }
            send(&[character]);
        }
        true
    }

    /// Ends a stream's row.  Whether it is not shown.
    fn finish(&mut self, number: u8, full: bool, send: &mut impl FnMut(&[u8])) -> bool {
        let place = self.place(number);
        let Some(stream) = self.streams.get(usize::from(number)) else {
            return false;
        };
        if place == 2 {
            self.close(send);
        }
        if place == 0 || place == 2 || (place == 1 && stream.length == 0) {
            stream.mark(digit(number), send);
            send(stream.text());
        }
        if place != 3 {
            send(ENDING);
        }
        if place == 2 {
            self.show_last(send);
        }
        if let Some(stream) = self.streams.get_mut(usize::from(number)) {
            stream.length = 0;
            stream.goes_on = full;
        }
        place == 3
    }
}

/// The digit of a stream.
const fn digit(stream: u8) -> u8 {
    b'0'.saturating_add(stream)
}

/// Whose stream this is.
fn listener(stream: u8) -> Listener {
    stream.checked_sub(1).map(|number| VmId::new(number.into()))
}
