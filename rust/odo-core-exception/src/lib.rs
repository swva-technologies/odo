// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that hands a guest an exception,
//! `Odo.Core.Exception`.
//!
//! When the monitor does not answer an exit, the guest's own kernel must see an
//! exception as if the processor had raised it.  [`deliver`] says what that
//! leaves in each register.  `Odo.Refinement.Exception` proves the three values
//! the core computes to be those of `Odo.Spec.Exception`; the others are moved,
//! not computed.
//!
//! What a guest's registers hold is [`Untrusted`], before and after: the monitor
//! writes these values back and has nothing to decide from them.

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
    pub use super::linked::{
        odo_core_exception_status as status, odo_core_exception_syndrome as syndrome,
        odo_core_exception_vector as vector,
    };
}

/// Why the guest is given an exception.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// What it executed is undefined to it.
    Undefined,
    /// The instruction or data abort that exited is refused.
    Abort,
    /// The debug exception that exited is the guest's own.
    Debug,
}

/// What the exit found in the guest's registers and reported about it.
pub struct Interrupted {
    /// The program counter, of the instruction that exited.
    pub pc: Untrusted<u64>,
    /// The processor status (`SPSR_EL2`).
    pub status: Untrusted<u64>,
    /// The exit's syndrome (`ESR_EL2`).
    pub syndrome: Untrusted<u64>,
    /// The address the exit reported (`FAR_EL2`).
    pub address: Untrusted<u64>,
    /// The guest's `VBAR_EL1`.
    pub vector_table: Untrusted<u64>,
    /// The guest's `SCTLR_EL1`.
    pub control: Untrusted<u64>,
}

/// What to write to the guest's registers.  Every register not named keeps its
/// value.
pub struct Entry {
    /// The program counter.
    pub pc: Untrusted<u64>,
    /// The processor status.
    pub status: Untrusted<u64>,
    /// `ELR_EL1`.
    pub elr: Untrusted<u64>,
    /// `SPSR_EL1`.
    pub spsr: Untrusted<u64>,
    /// `ESR_EL1`.
    pub esr: Untrusted<u64>,
    /// `FAR_EL1`, if it changes.
    pub far: Option<Untrusted<u64>>,
}

/// Takes an exception to the guest's EL1.
#[inline]
pub fn deliver(reason: Reason, from: Interrupted) -> Entry {
    let reason = match reason {
        Reason::Undefined => 0,
        Reason::Abort => 1,
        Reason::Debug => 2,
    };
    let status = open(from.status);
    let syndrome = words::syndrome(reason, open(from.syndrome), status);
    Entry {
        pc: Untrusted::new(words::vector(status, open(from.vector_table))),
        status: Untrusted::new(words::status(status, open(from.control))),
        elr: from.pc,
        spsr: Untrusted::new(status),
        esr: Untrusted::new(syndrome & 0xffff_ffff),
        far: (syndrome >> 32 != 0).then_some(from.address),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A guest's kernel or program, with a register value that names each input.
    fn interrupted(status: u64, syndrome: u64) -> Interrupted {
        Interrupted {
            pc: Untrusted::new(0x1111),
            status: Untrusted::new(status),
            syndrome: Untrusted::new(syndrome),
            address: Untrusted::new(0x2222),
            vector_table: Untrusted::new(0x8000),
            control: Untrusted::new(0),
        }
    }

    fn registers(entry: Entry) -> ([u64; 5], Option<u64>) {
        let Entry {
            pc,
            status,
            elr,
            spsr,
            esr,
            far,
        } = entry;
        ([pc, status, elr, spsr, esr].map(open), far.map(open))
    }

    #[test]
    fn each_value_reaches_its_register() {
        // A kernel's refused load: same level, `FAR_EL1` written.
        let abort = deliver(Reason::Abort, interrupted(0x6000_0005, 0x9000_0046));
        assert_eq!(
            registers(abort),
            (
                [0x8200, 0x6040_03c5, 0x1111, 0x6000_0005, 0x9600_0050],
                Some(0x2222)
            )
        );
        // A program's undefined instruction: `FAR_EL1` keeps its value.
        let undefined = deliver(Reason::Undefined, interrupted(0, 0x6230_006f));
        assert_eq!(
            registers(undefined),
            ([0x8400, 0x0040_03c5, 0x1111, 0, 0x0200_0000], None)
        );
        // A program's `BRK #1`, handed back.
        let brk = deliver(Reason::Debug, interrupted(0, 0xf200_0001));
        assert_eq!(
            registers(brk),
            ([0x8400, 0x0040_03c5, 0x1111, 0, 0xf200_0001], None)
        );
    }
}
