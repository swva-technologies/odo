// SPDX-License-Identifier: MIT
//! Rust face of the proved core of a guest's timer, `Odo.Core.Timer`.
//!
//! The virtual timer is hardware.  A guest that uses the physical timer instead
//! reaches the monitor, which keeps a [`Timer`] for each virtual processor: it
//! answers the registers, says whether the interrupt line is up, and says in how many
//! ticks it will be, so that the kernel can wake the processor then.
//!
//! `Odo.Refinement.Timer` states the calls each function here makes, as `read`,
//! `write`, `line` and `delay`, and proves over any run of writes that they do what
//! `Odo.Spec.Timer` says.  `odo-core-image` replays whole runs through this face.

#![no_std]

use odo_core_system_register::TimerRegister;
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The emulated physical timer of one virtual processor.
///
/// `system` is always the system count now.  The guest's count is `offset` behind
/// it.
#[derive(Clone, Copy, Debug)]
pub struct Timer {
    /// `ENABLE` in bit 0 and `IMASK` in bit 1.
    control: u64,
    compare: u64,
    offset: u64,
}

impl Timer {
    /// The timer after reset: off.
    #[must_use]
    pub const fn new(offset: u64) -> Self {
        Self {
            control: 0,
            compare: 0,
            offset,
        }
    }

    /// The guest goes on after it was held, and counts from here now.  So what it set its timer to is
    /// as far away as it was then.
    pub fn resumed(&mut self, offset: u64) {
        self.offset = offset;
    }

    /// What the guest reads.
    #[must_use]
    pub fn read(&self, register: TimerRegister, system: u64) -> u64 {
        let register = match register {
            TimerRegister::Count => 0,
            TimerRegister::Remaining => 1,
            TimerRegister::Control => 2,
            TimerRegister::Compare => 3,
        };
        linked::odo_core_timer_read(register, self.control, self.compare, self.count(system))
    }

    /// The guest writes.  The count is read-only.
    pub fn write(&mut self, register: TimerRegister, value: Untrusted<u64>, system: u64) {
        let value = open(value);
        match register {
            TimerRegister::Count => {}
            TimerRegister::Remaining => {
                self.compare = linked::odo_core_timer_remaining(self.count(system), value);
            }
            TimerRegister::Control => self.control = linked::odo_core_timer_control(value),
            TimerRegister::Compare => self.compare = value,
        }
    }

    /// Whether the interrupt line is up.
    #[must_use]
    pub fn line(&self, system: u64) -> bool {
        linked::odo_core_timer_line(self.control, self.compare, self.count(system)) == 1
    }

    /// In how many ticks the line will be up if the guest writes nothing: 0 if it is
    /// up now, `None` if it never will be.
    #[must_use]
    pub fn delay(&self, system: u64) -> Option<u64> {
        (linked::odo_core_timer_armed(self.control) == 1)
            .then(|| linked::odo_core_timer_delay(self.compare, self.count(system)))
    }

    /// The count the guest reads.
    fn count(&self, system: u64) -> u64 {
        linked::odo_core_timer_count(system, self.offset)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_line_rises_at_the_deadline_and_a_mask_holds_it_down() {
        let mut timer = Timer::new(1000);
        assert_eq!(timer.delay(5000), None);
        timer.write(TimerRegister::Remaining, Untrusted::new(50), 5000);
        timer.write(TimerRegister::Control, Untrusted::new(1), 5000);
        assert_eq!(timer.read(TimerRegister::Count, 5000), 4000);
        assert_eq!(timer.read(TimerRegister::Compare, 5000), 4050);
        assert_eq!(timer.delay(5010), Some(40));
        assert!(!timer.line(5049));
        assert!(timer.line(5050));
        assert_eq!(timer.delay(5060), Some(0));
        assert_eq!(timer.read(TimerRegister::Control, 5050), 5);
        timer.write(TimerRegister::Control, Untrusted::new(3), 5050);
        assert!(!timer.line(5050));
        assert_eq!(timer.delay(5050), None);
        assert_eq!(timer.read(TimerRegister::Control, 5050), 7);
    }

    #[test]
    fn a_guest_that_was_held_waits_no_less() {
        let mut timer = Timer::new(1000);
        timer.write(TimerRegister::Remaining, Untrusted::new(50), 5000);
        timer.write(TimerRegister::Control, Untrusted::new(1), 5000);
        // Held from 5010 to 9010.
        timer.resumed(5000);
        assert_eq!(timer.read(TimerRegister::Count, 9010), 4010);
        assert_eq!(timer.delay(9010), Some(40));
    }
}
