// SPDX-License-Identifier: MIT
//! Rust face of the proved core of a guest's real-time clock, `Odo.Core.Clock`.
//!
//! The guest sees a clock of the type `arm,pl031` that counts seconds since the beginning of 1970
//! and has no alarm.  It may set it, which changes nothing but its own [`Clock`].
//! `Odo.Refinement.Clock` proves that the core answers as `Odo.Spec.Clock` does.

#![no_std]

use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The size of the clock's registers in bytes.
pub const SIZE: u64 = 0x1000;

/// One guest's clock.
///
/// `now` is always the host's time in seconds since the beginning of 1970.
#[derive(Clone, Copy, Debug, Default)]
pub struct Clock {
    /// How many seconds the guest is ahead of the host, modulo 2^32.
    ahead: u64,
}

impl Clock {
    /// A clock that shows the host's time.
    #[must_use]
    pub const fn new() -> Self {
        Self { ahead: 0 }
    }

    /// What the guest reads at an offset.
    #[inline]
    #[must_use]
    pub fn read(&self, offset: u64, now: u64) -> u64 {
        linked::odo_core_clock_read(offset, now, self.ahead)
    }

    /// The guest writes at an offset.
    #[inline]
    pub fn write(&mut self, offset: u64, value: Untrusted<u64>, now: u64) {
        self.ahead = linked::odo_core_clock_write(offset, open(value), now, self.ahead);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_clock_that_was_set_goes_on_from_there() {
        let mut clock = Clock::new();
        assert_eq!(clock.read(0, 1_800_000_000), 1_800_000_000);
        // Backwards, and then forwards to where 32 bits end.
        clock.write(8, Untrusted::new(1000), 1_800_000_000);
        assert_eq!(clock.read(0, 1_800_000_007), 1007);
        clock.write(8, Untrusted::new(0xffff_ffff), 1_800_000_010);
        assert_eq!(clock.read(0, 1_800_000_012), 1);
        // No other register sets it.
        clock.write(0, Untrusted::new(5), 1_800_000_012);
        assert_eq!(clock.read(0, 1_800_000_012), 1);
    }
}
