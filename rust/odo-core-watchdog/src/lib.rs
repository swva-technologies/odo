// SPDX-License-Identifier: MIT
//! Rust face of the proved core of a guest's watchdog, `Odo.Core.Watchdog`.
//!
//! The guest sees a watchdog of the type `arm,sbsa-gwdt`, which is off until the guest wants it.  From
//! then on the guest has to pet it every so often.  If it does not, the watchdog warns it with an
//! interrupt, and after as much time again it says that the guest hangs.
//!
//! `Odo.Refinement.Watchdog` proves that the core does as `Odo.Spec.Watchdog` says, for counts
//! below 2^63.  `odo-core-image` replays whole runs of a watchdog through this face.

#![no_std]

use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The size of the watchdog's two pages of registers in bytes.
pub const SIZE: u64 = 0x2000;

/// The bits of the status that say that the time was over, once and twice.
const WARNS: u64 = 2;
const HUNG: u64 = 4;

/// One guest's watchdog.
///
/// `now` is always what the guest counts, which never goes down.
#[derive(Clone, Copy, Debug, Default)]
pub struct Watchdog {
    status: u64,
    ticks: u64,
    last: u64,
}

impl Watchdog {
    /// A watchdog that is off, as a guest finds it when it begins.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            status: 0,
            ticks: 0,
            last: 0,
        }
    }

    /// The guest counts `now`.  This may be called as often as is convenient, and changes nothing but
    /// what the time that went by changes.  The guest hangs if [`Self::hung`] says so then.
    #[inline]
    pub fn pass(&mut self, now: u64) {
        let Self {
            status,
            ticks,
            last,
        } = *self;
        self.status = linked::odo_core_watchdog_pass_status(status, ticks, last, now);
        self.last = linked::odo_core_watchdog_pass_last(status, ticks, last, now);
    }

    /// Whether its interrupt is up, as of the last [`Self::pass`].
    #[inline]
    #[must_use]
    pub const fn warns(&self) -> bool {
        self.status & WARNS != 0
    }

    /// Whether the guest let the time run out twice, as of the last [`Self::pass`].  To be asked before
    /// the guest writes to the watchdog, which it might save itself with.
    #[inline]
    #[must_use]
    pub const fn hung(&self) -> bool {
        self.status & HUNG != 0
    }

    /// In how many ticks one of the two changes if the guest does nothing.
    #[inline]
    #[must_use]
    pub fn delay(&self, now: u64) -> Option<u64> {
        // As of `now`, like all the rest.
        let mut then = *self;
        then.pass(now);
        linked::odo_core_watchdog_quiet(then.status, then.last, now).checked_add(1)
    }

    /// What the guest reads at an offset, by an access of 32 bits.
    #[inline]
    #[must_use]
    pub fn read(&mut self, offset: u64, now: u64) -> u64 {
        self.pass(now);
        linked::odo_core_watchdog_read(offset, self.status, self.ticks, self.last)
    }

    /// The guest writes at an offset, by an access of 32 bits.
    #[inline]
    pub fn write(&mut self, offset: u64, value: Untrusted<u64>, now: u64) {
        self.pass(now);
        let Self {
            status,
            ticks,
            last,
        } = *self;
        let value = open(value);
        self.status = linked::odo_core_watchdog_write_status(offset, value, status);
        self.ticks = linked::odo_core_watchdog_write_ticks(offset, value, ticks);
        self.last = linked::odo_core_watchdog_write_last(offset, value, status, ticks, last, now);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CONTROL: u64 = 0;
    const TICKS: u64 = 8;
    const PET: u64 = 0x1000;

    #[test]
    fn a_guest_that_does_not_pet_it_is_warned_and_then_hangs() {
        let mut watchdog = Watchdog::new();
        watchdog.write(TICKS, Untrusted::new(100), 50);
        assert_eq!(watchdog.delay(60), None);
        watchdog.write(CONTROL, Untrusted::new(1), 1000);
        assert_eq!(watchdog.delay(1000), Some(101));
        watchdog.write(PET, Untrusted::new(0), 1100);
        watchdog.pass(1200);
        assert!(!watchdog.warns());
        watchdog.pass(1201);
        assert!(watchdog.warns() && !watchdog.hung());
        assert_eq!(watchdog.delay(1201), Some(101));
        // Petting it is still in time, and the guest reads that it is.
        assert_eq!(watchdog.read(CONTROL, 1301), 3);
        watchdog.write(PET, Untrusted::new(0), 1301);
        assert_eq!(watchdog.read(CONTROL, 1301), 1);
        // However late somebody looks.
        watchdog.pass(5000);
        assert!(watchdog.hung());
        assert_eq!(watchdog.delay(5000), None);
    }

    #[test]
    fn one_that_is_switched_off_says_nothing() {
        let mut watchdog = Watchdog::new();
        watchdog.write(CONTROL, Untrusted::new(1), 0);
        watchdog.pass(1);
        assert!(watchdog.warns());
        watchdog.write(CONTROL, Untrusted::new(0), 1);
        watchdog.pass(1 << 62);
        assert!(!watchdog.warns() && !watchdog.hung());
    }
}
