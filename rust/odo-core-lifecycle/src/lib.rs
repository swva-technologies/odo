// SPDX-License-Identifier: MIT
//! Rust face of the proved core that says what becomes of a guest, `Odo.Core.Lifecycle`.
//!
//! A [`Lifecycle`] is told what happens to its guest: what its manager asks for, and how the guest
//! ends by itself.  Its answer says what is to be done with the guest's processors and its memory.
//! `Odo.Spec.Lifecycle` proves that a guest that is held and let go on counts on from where it was,
//! that no two starts have one number, and that a guest that keeps ending by itself is started again
//! only as often as its allowance says.
//!
//! `Odo.Refinement.Lifecycle.step_eq_spec` states the calls that [`Lifecycle::happens`] makes.
//! `odo-core-image` replays whole lives through this face.

#![no_std]

use odo_core_allowance::Allowance;
pub use odo_core_allowance::Rate;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// Why a guest does not go on by itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// It switched itself off.
    Shutdown,
    /// It asked to be started again.
    Reset,
    /// It let its watchdog run out.
    Hung,
    /// It did what its machine has no answer to, or its monitor failed.
    Broken,
}

/// What happens to a guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// It is in its memory, and its first processor is about to run.
    Begun,
    /// Its manager has it held.  To be told once none of its processors runs any more, or what they
    /// counted until then they would count again.
    Pause,
    /// Its manager lets it go on.
    Resume,
    /// Its manager starts it, whether or not it ran.
    Start,
    /// Its manager stops it.
    Stop,
    /// The moment came that [`Lifecycle::delay`] said.
    Due,
    /// It ended by itself.
    Ended(End),
}

/// What is to be done about it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Action {
    /// Nothing.
    None,
    /// Its processors do not run until it goes on.
    Hold,
    /// Its processors run, and count from [`Lifecycle::origin`].
    Go,
    /// Its processors stop for good, if any runs.
    Halt,
    /// Its processors stop for good, its devices let go of its memory, and it is put there anew
    /// from what its manifest names.
    Start,
}

/// The number of the phase in which a guest waits to be started again, and of the one before its
/// first start.
const WAITING: u64 = 2;
const STOPPED: u64 = 4;

/// What is kept of a guest's life.
///
/// `now` is always the system's count, which never goes down.
#[derive(Clone, Copy, Debug)]
pub struct Lifecycle {
    /// Whether its manifest wants it started again when it ends by itself.
    restarted: bool,
    phase: u64,
    origin: u64,
    since: u64,
    starts: u64,
    allowance: Allowance,
}

impl Lifecycle {
    /// A guest before its first start.  If its manifest wants it `restarted` when it ends by itself,
    /// that happens no more often than the rate says.
    #[must_use]
    pub const fn new(restarted: bool, rate: Rate) -> Self {
        Self {
            restarted,
            phase: STOPPED,
            origin: 0,
            since: 0,
            starts: 0,
            allowance: Allowance::new(rate),
        }
    }

    /// Something happens to the guest.
    pub fn happens(&mut self, now: u64, event: Event) -> Action {
        let event = match event {
            Event::Begun => 0,
            Event::Pause => 1,
            Event::Resume => 2,
            Event::Start => 3,
            Event::Stop => 4,
            Event::Due => 5,
            Event::Ended(End::Shutdown) => 6,
            Event::Ended(End::Reset) => 7,
            Event::Ended(End::Hung) => 8,
            Event::Ended(End::Broken) => 9,
        };
        let restarted = self.restarted.into();
        let granted = if linked::odo_core_lifecycle_asks(self.phase, event, restarted) == 1 {
            self.allowance.take(now, 1)
        } else {
            0
        };
        let answer = linked::odo_core_lifecycle_next(self.phase, event, restarted, granted);
        self.origin =
            linked::odo_core_lifecycle_origin(self.phase, answer, self.origin, self.since, now);
        self.since = linked::odo_core_lifecycle_since(answer, self.since, now);
        self.starts = linked::odo_core_lifecycle_starts(answer, self.starts);
        self.phase = answer % 8;
        match answer / 8 {
            1 => Action::Hold,
            2 => Action::Go,
            3 => Action::Halt,
            4 => Action::Start,
            _ => Action::None,
        }
    }

    /// The system's count when the guest's was 0.
    #[must_use]
    pub const fn origin(&self) -> u64 {
        self.origin
    }

    /// How often it was started, which is a number that no start before the last had.
    #[must_use]
    pub const fn starts(&self) -> u64 {
        self.starts
    }

    /// In how many ticks it may be started again ([`Event::Due`]), if it waits for that.
    #[must_use]
    pub fn delay(&self, now: u64) -> Option<u64> {
        (self.phase == WAITING).then(|| self.allowance.delay(now))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_guest_counts_on_and_is_started_again_only_so_often() {
        let mut life = Lifecycle::new(true, Rate::new(100, 200).unwrap());
        assert_eq!(life.happens(1000, Event::Pause), Action::None);
        assert_eq!(life.happens(1000, Event::Start), Action::Start);
        assert_eq!(life.happens(1010, Event::Begun), Action::Go);
        assert_eq!(life.happens(1015, Event::Pause), Action::Hold);
        assert_eq!(life.happens(1040, Event::Resume), Action::Go);
        assert_eq!((life.origin(), life.starts()), (1035, 1));
        for now in [1050, 1060] {
            assert_eq!(life.happens(now, Event::Ended(End::Hung)), Action::Start);
            assert_eq!(life.happens(now, Event::Begun), Action::Go);
        }
        assert_eq!(life.happens(1070, Event::Ended(End::Reset)), Action::Halt);
        assert_eq!(life.delay(1070), Some(80));
        assert_eq!(life.happens(1149, Event::Due), Action::Halt);
        assert_eq!(life.happens(1150, Event::Due), Action::Start);
        assert_eq!((life.delay(1150), life.starts()), (None, 4));
        assert_eq!(life.happens(1160, Event::Begun), Action::Go);
        assert_eq!(
            life.happens(1170, Event::Ended(End::Shutdown)),
            Action::Halt
        );
        assert_eq!(life.happens(9999, Event::Due), Action::None);
    }
}
