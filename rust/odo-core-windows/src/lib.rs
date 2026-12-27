// SPDX-License-Identifier: MIT
//! Rust face of the proved core that says who draws each pixel of the screen,
//! `Odo.Core.Windows`.
//!
//! A [`Desk`] is a screen and the windows on it, the one in front first.  The
//! steps are those of `Odo.Spec.Windows.Desk`, and [`Desk::at`] runs the loop
//! that `Odo.Refinement.Windows.ask` states.  `ask_correct` there proves that it
//! names the pixel's owner, and `pixel_has_one_owner` and `frame_is_ours` say
//! what that means: a machine's picture is seen only inside its own place, never
//! in the bar, in a frame, or where a window in front of it is.
//!
//! A line is drawn from the left, each time up to where the answer ends, which
//! takes at most four answers for each window and one more (`goes_bounded`).

#![no_std]

use odo_types::{OdoError, VmId};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// Where a machine's picture is on the screen, without its frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// The column of its first pixel.
    pub x: u64,
    /// The line of its first pixel.
    pub y: u64,
    /// The pixels of each line that are shown.
    pub width: u64,
    /// The lines that are shown.
    pub height: u64,
}

/// Who draws a pixel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    /// Odo's bar.
    Bar,
    /// The ground behind the windows.
    Ground,
    /// The frame of this machine's window.
    Frame(VmId),
    /// This machine.
    Picture {
        /// The machine.
        machine: VmId,
        /// The pixel's column in the machine's picture.
        column: u64,
        /// Its line there.
        line: u64,
    },
}

/// Who draws from a pixel on, along its line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stretch {
    /// Who draws the first pixel.  A picture goes on with its next columns.
    pub owner: Owner,
    /// The column it ends before, right of the first pixel and on the screen.
    pub end: u64,
}

/// A window and its place, as the core's word.
#[derive(Clone, Copy, Debug)]
struct Window {
    machine: VmId,
    place: u64,
}

/// A screen with at most `N` windows.
#[derive(Clone, Debug)]
pub struct Desk<const N: usize> {
    width: u64,
    height: u64,
    /// The windows, the one in front first, then lines not in use.
    windows: [Window; N],
    count: usize,
}

impl<const N: usize> Desk<N> {
    /// A screen without windows, or nothing if a screen may not have this size.
    #[must_use]
    pub fn new(width: u64, height: u64) -> Option<Self> {
        let unused = Window {
            machine: VmId::new(0),
            place: 0,
        };
        (linked::odo_core_windows_screen(width, height) == 1).then_some(Self {
            width,
            height,
            windows: [unused; N],
            count: 0,
        })
    }

    /// Shows a machine's window in front of every other, with a picture of this
    /// size as near to the wanted place as it fits.
    ///
    /// # Errors
    ///
    /// [`OdoError::CapacityExhausted`] if there are `N` windows and none is the
    /// machine's.
    pub fn open(&mut self, machine: VmId, wanted: Place) -> Result<(), OdoError> {
        let place = self.fit(wanted);
        let position = self.position(machine).unwrap_or(self.count);
        *self
            .windows
            .get_mut(position)
            .ok_or(OdoError::CapacityExhausted)? = Window { machine, place };
        if position == self.count {
            self.count = self.count.saturating_add(1);
        }
        self.raise(machine);
        Ok(())
    }

    /// Closes a machine's window, if it has one.
    pub fn close(&mut self, machine: VmId) {
        if let Some(position) = self.position(machine) {
            if let Some(from) = self.windows.get_mut(position..self.count) {
                from.rotate_left(1);
                self.count = self.count.saturating_sub(1);
            }
        }
    }

    /// Moves a machine's window or changes its size, as [`Desk::open`] places it,
    /// and leaves it as far in front as it is.
    pub fn move_to(&mut self, machine: VmId, wanted: Place) {
        let place = self.fit(wanted);
        if let Some(window) = self.shown_mut().iter_mut().find(|w| w.machine == machine) {
            window.place = place;
        }
    }

    /// Puts a machine's window in front of every other.
    pub fn raise(&mut self, machine: VmId) {
        if let Some(position) = self.position(machine) {
            if let Some(to) = self.windows.get_mut(..=position) {
                to.rotate_right(1);
            }
        }
    }

    /// Where a machine's picture is, if it has a window.
    #[must_use]
    pub fn place(&self, machine: VmId) -> Option<Place> {
        let Window { place, .. } = self.shown().iter().find(|w| w.machine == machine)?;
        Some(Place {
            x: place & 0xffff,
            y: place >> 16 & 0xffff,
            width: place >> 32 & 0xffff,
            height: place >> 48,
        })
    }

    /// Who draws from column `x` of line `y` on, or nothing off the screen.
    #[inline]
    #[must_use]
    pub fn at(&self, x: u64, y: u64) -> Option<Stretch> {
        if x >= self.width || y >= self.height {
            return None;
        }
        let mut answer = linked::odo_core_windows_start(self.width, y);
        let mut windows = self.shown().iter();
        let mut machine = VmId::new(0);
        while answer < 0x1_0000 {
            let Some(window) = windows.next() else { break };
            machine = window.machine;
            answer = linked::odo_core_windows_look(x, y, answer, window.place);
        }
        let owner = match answer >> 16 & 0xffff {
            0 => Owner::Ground,
            1 => Owner::Frame(machine),
            2 => Owner::Picture {
                machine,
                column: answer >> 32 & 0xffff,
                line: answer >> 48,
            },
            _ => Owner::Bar,
        };
        Some(Stretch {
            owner,
            end: answer & 0xffff,
        })
    }

    /// The core's word for the place nearest to `wanted`.
    fn fit(&self, wanted: Place) -> u64 {
        linked::odo_core_windows_place(
            self.width,
            self.height,
            wanted.x,
            wanted.y,
            wanted.width,
            wanted.height,
        )
    }

    fn position(&self, machine: VmId) -> Option<usize> {
        self.shown().iter().position(|w| w.machine == machine)
    }

    fn shown(&self) -> &[Window] {
        self.windows.get(..self.count).unwrap_or_default()
    }

    fn shown_mut(&mut self) -> &mut [Window] {
        self.windows.get_mut(..self.count).unwrap_or_default()
    }
}
