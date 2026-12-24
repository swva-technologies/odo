// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that answers a guest's trapped system
//! registers, `Odo.Core.SystemRegister`.
//!
//! [`classify`] says how a trapped access is answered.  Every encoding that
//! `Odo.Spec.SystemRegister` does not list is [`Answer::Undefined`], and so the
//! guest takes the exception the processor would have raised.  An identification
//! register shows only the fields the specification lists
//! ([`IdRegister::view`]).  `Odo.Refinement.SystemRegister` proves both, for every
//! syndrome and every hardware value.

#![no_std]

use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code, unreachable_pub)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's functions on plain words, for the replay of the specification's
/// vectors.
pub mod words {
    pub use super::linked::{odo_core_sysreg_classify as classify, odo_core_sysreg_view as view};
}

/// An identification register of the space `op0` 3, `op1` 0, `CRn` 0.
///
/// Only [`classify`] makes one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdRegister(u8);

impl IdRegister {
    /// Its `CRm`, 1 to 7.
    #[inline]
    pub const fn crm(self) -> u8 {
        self.0 >> 3
    }

    /// Its `op2`, 0 to 7.
    #[inline]
    pub const fn op2(self) -> u8 {
        self.0 & 7
    }

    /// What the guest reads where the hardware's register holds `hardware`.
    #[inline]
    pub fn view(self, hardware: u64) -> u64 {
        words::view(self.0.into(), hardware)
    }
}

/// A register of the physical timer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimerRegister {
    /// `CNTPCT_EL0`, the count.
    Count,
    /// `CNTP_TVAL_EL0`.
    Remaining,
    /// `CNTP_CTL_EL0`.
    Control,
    /// `CNTP_CVAL_EL0`.
    Compare,
}

/// How an access is answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// It is undefined to the guest.
    Undefined,
    /// A read gives zero, a write does nothing.
    Zero,
    /// A read of an identification register.
    Identification(IdRegister),
    /// The emulated physical timer.
    Timer(TimerRegister),
}

/// A trapped access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    /// The general-purpose register transferred, 0 to 31; 31 is the zero
    /// register.
    pub register: u8,
    /// Whether the guest reads the system register.
    pub read: bool,
    /// How it is answered.
    pub answer: Answer,
}

/// Says what the access a syndrome of `odo-core-decode`'s `Kind::SystemRegister`
/// describes was, and how it is answered.
#[inline]
pub fn classify(esr: Untrusted<u64>) -> Access {
    let [low, class, id, ..] = words::classify(open(esr)).to_le_bytes();
    Access {
        register: low & 0x1f,
        read: low & 0x20 != 0,
        answer: match class {
            1 => Answer::Zero,
            2 => Answer::Identification(IdRegister(id)),
            4 => Answer::Timer(TimerRegister::Count),
            5 => Answer::Timer(TimerRegister::Remaining),
            6 => Answer::Timer(TimerRegister::Control),
            7 => Answer::Timer(TimerRegister::Compare),
            _ => Answer::Undefined,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_field_is_read_from_its_place() {
        // `mrs x3, id_aa64mmfr2_el1`.
        let access = classify(Untrusted::new(0x6234_006f));
        assert_eq!((access.register, access.read), (3, true));
        let Answer::Identification(id) = access.answer else {
            panic!("{access:?}");
        };
        assert_eq!((id.crm(), id.op2()), (7, 2));
        assert_eq!(id.view(u64::MAX), 0xf_00ff);

        // `msr cntp_ctl_el0, xzr`, and the timer's other registers.
        let access = classify(Untrusted::new(0x6232_fbe4));
        assert_eq!((access.register, access.read), (31, false));
        assert_eq!(access.answer, Answer::Timer(TimerRegister::Control));
        let answer = |esr| classify(Untrusted::new(esr)).answer;
        assert_eq!(answer(0x6232_f801), Answer::Timer(TimerRegister::Count));
        assert_eq!(answer(0x6230_f805), Answer::Timer(TimerRegister::Remaining));
        assert_eq!(answer(0x6234_f805), Answer::Timer(TimerRegister::Compare));

        // `mrs x0, mdscr_el1`, and `mrs x0, pmcr_el0`.
        assert_eq!(answer(0x6224_0005), Answer::Zero);
        assert_eq!(answer(0x6230_e419), Answer::Undefined);
    }
}
