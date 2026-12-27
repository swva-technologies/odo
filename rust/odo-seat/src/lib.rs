// SPDX-License-Identifier: MIT
//! The seat: one keyboard and one pointer in front of the windows, and which machine they are for.
//!
//! The proved core of `odo-core-focus` says who hears an event, and nothing here tells anybody
//! an event but through it.  What is left is
//!
//! * the user's choice.  While Odo hears, after the chord and at the start, a digit chooses the
//!   window with that number, and so does a click on it.  The chosen window comes to the front;
//! * where the pointer is.  The seat's pointer is somewhere on the screen, and a machine is told
//!   where that is in its own picture.  While the pointer is anywhere else, on a frame, on the bar or on another
//!   window, the machine is told of no movement, wheel or button that goes down.
//!
//! It allocates nothing.

#![no_std]
#![forbid(unsafe_code)]

use odo_core_focus::{Listener, Said, Seat};
use odo_core_virtio_input::Event;
use odo_core_windows::{Desk, Owner, Place};
use odo_types::{OdoError, VmId};

/// The places that a pointer can be at on either axis, from 0.
const PLACES: u64 = 0x8000;
/// The codes of the buttons, and the first of them.
const BUTTONS: core::ops::RangeInclusive<u16> = 0x110..=0x117;
const LEFT: u16 = 0x110;
/// The code of the key `1`.  Those up to `9` follow.
const FIRST_DIGIT: u16 = 2;
const DIGITS: usize = 9;

/// A window as it was opened.
#[derive(Clone, Copy, Debug)]
struct Opened {
    machine: VmId,
    /// Whether the manifest lets its machine hear.
    hears: bool,
    /// The size of the machine's whole picture, of which the window may show less.
    size: [u64; 2],
}

/// The keyboard, the pointer and at most `N` windows.
#[derive(Clone, Debug)]
pub struct Control<const N: usize> {
    desk: Desk<N>,
    seat: Seat,
    /// The windows in the order of their digits.
    opened: [Option<Opened>; N],
    size: [u64; 2],
    /// Where the pointer is, in [`PLACES`].
    pointer: [u16; 2],
    /// Whether it moved since anybody was told.
    moved: bool,
}

impl<const N: usize> Control<N> {
    /// A screen without windows, or nothing if a screen may not have this size.
    #[must_use]
    pub fn new(width: u64, height: u64) -> Option<Self> {
        Some(Self {
            desk: Desk::new(width, height)?,
            seat: Seat::new(),
            opened: [None; N],
            size: [width, height],
            pointer: [0; 2],
            moved: false,
        })
    }

    /// Shows a machine's window, with its whole picture if that fits.  It gets the next digit.
    ///
    /// # Errors
    ///
    /// [`OdoError::CapacityExhausted`] if there are `N` windows, or the machine has one.
    pub fn open(&mut self, machine: VmId, hears: bool, wanted: Place) -> Result<(), OdoError> {
        if self.find(machine).is_some() {
            return Err(OdoError::CapacityExhausted);
        }
        let mut places = self.opened.iter_mut();
        let place = places
            .find(|place| place.is_none())
            .ok_or(OdoError::CapacityExhausted)?;
        self.desk.open(machine, wanted)?;
        *place = Some(Opened {
            machine,
            hears,
            size: [wanted.width, wanted.height],
        });
        Ok(())
    }

    /// The windows and their places.
    #[must_use]
    pub const fn desk(&self) -> &Desk<N> {
        &self.desk
    }

    /// Who hears.
    #[must_use]
    pub const fn focus(&self) -> Listener {
        self.seat.focus()
    }

    /// The column and the line of the screen that the pointer points at.
    #[must_use]
    pub fn pointer(&self) -> (u64, u64) {
        let [across, down] = self.pointer.map(u64::from);
        let [width, height] = self.size;
        // A screen has at most 4096 pixels either way.
        let pixel = |place: u64, size: u64| place.saturating_mul(size) / PLACES;
        (pixel(across, width), pixel(down, height))
    }

    /// Takes an event from the keyboard or the pointer, and says who hears what of it.
    pub fn take(&mut self, event: Event, mut say: impl FnMut(Said)) {
        let [across, down] = &mut self.pointer;
        match event {
            Event::Across(place) => {
                *across = place;
                self.moved = true;
                return;
            }
            Event::Downwards(place) => {
                *down = place;
                self.moved = true;
                return;
            }
            Event::Report | Event::Key { .. } | Event::Wheel { .. } => {}
        }
        // What a button or a wheel does, it does where the pointer is.
        let inside = self.point(&mut say);
        let is_pointers = match event {
            Event::Key { code, down } => down && BUTTONS.contains(&code),
            Event::Wheel { .. } => true,
            _ => false,
        };
        if is_pointers && !inside {
            if self.focus().is_none()
                && event
                    == (Event::Key {
                        code: LEFT,
                        down: true,
                    })
            {
                self.click(say);
            }
            return;
        }
        let odo_heard = self.focus().is_none();
        self.seat.take(event, &mut say);
        if let (true, Event::Key { code, down: true }) = (odo_heard, event) {
            let digit = code.checked_sub(FIRST_DIGIT).map(usize::from);
            let chosen = digit
                .filter(|digit| *digit < DIGITS)
                .and_then(|digit| self.opened.get(digit).copied().flatten());
            if let Some(Opened { machine, .. }) = chosen {
                self.choose(machine, say);
            }
        }
    }

    /// Brings a machine's window to the front, and has the machine hear if it may.
    fn choose(&mut self, machine: VmId, say: impl FnMut(Said)) {
        let Some(Opened { hears, .. }) = self.find(machine) else {
            return;
        };
        self.desk.raise(machine);
        if hears {
            self.seat.turn_to(Some(machine), say);
            self.moved = true;
        }
    }

    /// Chooses the window that the pointer is on.
    fn click(&mut self, say: impl FnMut(Said)) {
        let (x, y) = self.pointer();
        if let Some(Owner::Frame(machine) | Owner::Picture { machine, .. }) =
            self.desk.at(x, y).map(|stretch| stretch.owner)
        {
            self.choose(machine, say);
        }
    }

    /// Whether the pointer is in the picture of the machine that hears.  If it moved since, the
    /// machine is told where it is there.
    fn point(&mut self, say: &mut impl FnMut(Said)) -> bool {
        let (x, y) = self.pointer();
        let owner = self.desk.at(x, y).map(|stretch| stretch.owner);
        let Some(Owner::Picture {
            machine,
            column,
            line,
        }) = owner.filter(|_| self.focus().is_some())
        else {
            return false;
        };
        if self.focus() != Some(machine) {
            return false;
        }
        let Some(Opened { size, .. }) = self.find(machine) else {
            return false;
        };
        if core::mem::take(&mut self.moved) {
            let [width, height] = size;
            self.seat
                .take(Event::Across(middle(column, width)), &mut *say);
            self.seat
                .take(Event::Downwards(middle(line, height)), &mut *say);
        }
        true
    }

    fn find(&self, machine: VmId) -> Option<Opened> {
        let mut opened = self.opened.iter().flatten();
        opened.find(|window| window.machine == machine).copied()
    }
}

/// The place in the middle of one of `size` pixels.
fn middle(pixel: u64, size: u64) -> u16 {
    let twice = pixel.saturating_mul(2).saturating_add(1);
    let place = twice
        .saturating_mul(PLACES)
        .checked_div(size.saturating_mul(2));
    place
        .and_then(|place| u16::try_from(place).ok())
        .unwrap_or(0)
}
