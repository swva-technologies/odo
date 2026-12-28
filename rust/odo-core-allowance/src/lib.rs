// SPDX-License-Identifier: MIT
//! Rust face of the proved core that limits how much of a scarce thing each guest takes,
//! `Odo.Core.Allowance`.
//!
//! An [`Allowance`] grows by a unit every so many ticks, up to a limit, and what its guest is
//! given is taken off.  `Odo.Spec.Allowance.run_bounded` proves that a guest gets no more in any
//! stretch of time than the rate says, whatever it asks for.
//!
//! `Odo.Refinement.Allowance.take_eq_spec` states the two calls that [`Allowance::take`] makes.
//! `odo-core-image` replays whole runs through this face.

#![no_std]

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The longest burst in ticks.  With it and a count below 2^63 no sum passes the end of a word.
const LONGEST: u64 = 1 << 62;

/// How fast an allowance grows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rate {
    cost: u64,
    burst: u64,
}

impl Rate {
    /// One unit every `cost` ticks, for at most `burst` ticks, or `None` if there could never be
    /// a unit or one would cost nothing.
    #[must_use]
    pub const fn new(cost: u64, burst: u64) -> Option<Self> {
        if 0 < cost && cost <= burst && burst <= LONGEST {
            Some(Self { cost, burst })
        } else {
            None
        }
    }
}

/// What one guest may take.
///
/// `now` is always the count of ticks now, which never goes down.
#[derive(Clone, Copy, Debug)]
pub struct Allowance {
    rate: Rate,
    /// The count at which it is whole again.
    whole: u64,
}

impl Allowance {
    /// A whole allowance.
    #[must_use]
    pub const fn new(rate: Rate) -> Self {
        Self { rate, whole: 0 }
    }

    /// Takes as many units as are wanted, or as there are, and says how many.
    #[must_use]
    pub fn take(&mut self, now: u64, wanted: u64) -> u64 {
        let Rate { cost, burst } = self.rate;
        let granted = linked::odo_core_allowance_grant(now, self.whole, wanted, cost, burst);
        self.whole = linked::odo_core_allowance_after(now, self.whole, granted, cost);
        granted
    }

    /// In how many ticks there is a unit: 0 if there is one now.
    #[must_use]
    pub fn delay(&self, now: u64) -> u64 {
        let Rate { cost, burst } = self.rate;
        linked::odo_core_allowance_delay(now, self.whole, cost, burst)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_guest_gets_a_burst_and_then_what_grows_back() {
        let mut allowance = Allowance::new(Rate::new(10, 100).unwrap());
        assert_eq!(allowance.take(5000, 64), 10);
        assert_eq!(allowance.take(5000, 64), 0);
        assert_eq!(allowance.delay(5000), 10);
        assert_eq!(allowance.take(5009, 64), 0);
        assert_eq!(allowance.take(5035, 64), 3);
        // However long it takes nothing, it has no more than a burst.
        assert_eq!(allowance.take(1 << 40, 64), 10);
    }
}
