// SPDX-License-Identifier: MIT
//! Rust face of the proved core of a guest's development console,
//! `Odo.Core.Console`.
//!
//! The guest sees a UART of the type `arm,pl011` that only transmits, takes every byte at
//! once and keeps no state.  `Odo.Refinement.Console` proves that the core answers as
//! `Odo.Spec.Console` does.

#![no_std]

use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The size of the console's registers in bytes.
pub const SIZE: u64 = 0x1000;

/// What a guest reads at an offset.
#[inline]
#[must_use]
pub fn read(offset: u64) -> u64 {
    linked::odo_core_console_read(offset)
}

/// The byte a guest sends by a write at an offset, if it sends one.
///
/// It is any byte the guest likes, a terminal's control codes among them.
#[inline]
#[must_use]
pub fn write(offset: u64, value: Untrusted<u64>) -> Option<u8> {
    let [byte, sent, ..] = linked::odo_core_console_write(offset, open(value)).to_le_bytes();
    (sent == 1).then_some(byte)
}
