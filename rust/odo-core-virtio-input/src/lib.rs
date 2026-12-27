// SPDX-License-Identifier: MIT
//! Rust face of the proved core of what a keyboard and a pointer tell a guest's driver,
//! `Odo.Core.VirtioInput`.
//!
//! [`Configuration`] answers the driver's questions about the device, and [`Kind::encode`]
//! writes an event if the device may say it.  `Odo.Refinement.VirtioInput` proves that the
//! core does both as `Odo.Spec.VirtioInput` says (`space_words`, `question_correct`,
//! `event_correct`), and a device says only what it announced (`said_is_announced`).

#![no_std]

use odo_core_decode::Width;
use odo_core_virtio_device::field;
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// Something that the keyboard or the pointer says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The events since the last of these belong together.
    Report,
    /// A key or a button went down or up.
    Key {
        /// Its code in Linux's numbering.
        code: u16,
        /// It went down.
        down: bool,
    },
    /// The pointer is so far from the left.
    Across(u16),
    /// The pointer is so far from the top.
    Downwards(u16),
    /// A wheel turned: away from the user, or to the right if it is `sideways`.
    Wheel {
        /// It is the wheel for left and right.
        sideways: bool,
        /// How far.
        steps: i32,
    },
}

/// The bytes in an event, as a device writes it.
pub const EVENT: usize = 8;

/// Which device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Keys.
    Keyboard,
    /// A place, buttons and wheels.
    Pointer,
}

impl Kind {
    /// The device's number in the core.
    const fn number(self) -> u64 {
        match self {
            Self::Keyboard => 0,
            Self::Pointer => 1,
        }
    }

    /// An event as this device writes it, or `None` if it may not say it.
    #[must_use]
    pub fn encode(self, event: Event) -> Option<[u8; EVENT]> {
        let (kind, code, value) = match event {
            Event::Report => (0, 0, 0),
            Event::Key { code, down } => (1, code.into(), down.into()),
            Event::Across(place) => (3, 0, place.into()),
            Event::Downwards(place) => (3, 1, place.into()),
            Event::Wheel { sideways, steps } => (
                2,
                if sideways { 6 } else { 8 },
                steps.cast_unsigned().into(),
            ),
        };
        match linked::odo_core_input_event(self.number(), kind, code, value) {
            u64::MAX => None,
            word => Some(word.to_le_bytes()),
        }
    }
}

/// A device's configuration space, with the question that its driver asked last.
#[derive(Clone, Copy, Debug)]
pub struct Configuration {
    device: Kind,
    /// What about in bits 0 to 7, and which of them in bits 8 to 15.
    question: u64,
}

impl Configuration {
    /// The configuration before the driver asked anything.
    #[must_use]
    pub const fn new(device: Kind) -> Self {
        Self {
            device,
            question: 0,
        }
    }

    /// What the driver reads at an offset, which is a multiple of the width.  Past the end
    /// are zeros.
    #[must_use]
    pub fn read(&self, offset: u64, width: Width) -> u64 {
        let word =
            linked::odo_core_input_configuration(self.device.number(), self.question, offset / 8);
        field(offset, width, word)
    }

    /// The driver writes, which changes nothing unless it asks something.
    pub fn write(&mut self, offset: u64, width: Width, value: Untrusted<u64>) {
        self.question =
            linked::odo_core_input_question(self.question, offset, width.bytes(), open(value));
    }
}
