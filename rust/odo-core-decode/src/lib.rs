// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved syndrome decoder, `Odo.Core.Decode`.
//!
//! The decoder is Lean code, compiled and linked by `rust/core-build`.
//! `Odo.Refinement.Decode.decode_eq_spec` proves that it meets the
//! specification `Odo.Spec.Decode`, whose types this crate mirrors.  Nothing
//! here decides anything: [`decode`] calls the core and reads the fields of
//! the word it answers with, at the positions `Odo/Core/Decode.lean` states.
//! `odo-core-image` replays the specification's vectors through this face.

#![no_std]

use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script from the signature it also
/// asserts on the C function.
#[allow(unsafe_code, unreachable_pub)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// How many bytes an access moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    /// One byte.
    Byte,
    /// Two bytes.
    Half,
    /// Four bytes.
    Word,
    /// Eight bytes.
    Double,
}

/// Why an access faulted.  A `u8` is the translation table level, 0 to 3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// An address was out of range for its translation table.
    AddressSize(u8),
    /// No translation exists.
    Translation(u8),
    /// The access flag was clear.
    AccessFlag(u8),
    /// The translation forbids the access.
    Permission(u8),
    /// A synchronous external abort on the access itself.
    ExternalAbort,
    /// A synchronous external abort on a table walk.
    ExternalAbortOnWalk(u8),
    /// An alignment fault.
    Alignment,
    /// Any other code: the monitor has no way to continue the access.
    Other,
}

/// The access an instruction made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    /// How many bytes it moves.
    pub width: Width,
    /// Whether a loaded value is sign-extended.
    pub sign_extend: bool,
    /// The general-purpose register transferred, 0 to 31; 31 is the zero
    /// register.
    pub register: u8,
    /// Whether that register is used at 64 bits, not 32.
    pub wide: bool,
    /// Whether the access has acquire or release semantics.
    pub ordered: bool,
}

/// A data abort a guest took to the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataAbort {
    /// The access, or `None` when the syndrome does not describe it.
    pub access: Option<Access>,
    /// Whether it wrote (what `cache_maintenance` covers counts as
    /// a write).
    pub write: bool,
    /// Whether the guest's own table walk faulted, not its access.
    pub on_guest_walk: bool,
    /// Whether a cache maintenance or address translation instruction faulted
    /// (zeroing by `DC ZVA` is an ordinary write, not this).
    pub cache_maintenance: bool,
    /// Why it faulted.
    pub status: Status,
}

/// Decodes a syndrome register: `None` unless it is a data abort from a lower
/// exception level.
#[inline]
pub fn decode(esr: Untrusted<u64>) -> Option<DataAbort> {
    let answer = linked::odo_core_decode(open(esr));
    flag(answer, 25).then(|| DataAbort {
        access: flag(answer, 24).then(|| Access {
            width: match field(answer, 22, 2) {
                0 => Width::Byte,
                1 => Width::Half,
                2 => Width::Word,
                _ => Width::Double,
            },
            sign_extend: flag(answer, 21),
            register: field(answer, 16, 5),
            wide: flag(answer, 15),
            ordered: flag(answer, 14),
        }),
        write: flag(answer, 6),
        on_guest_walk: flag(answer, 7),
        cache_maintenance: flag(answer, 8),
        status: {
            let level = field(answer, 0, 2);
            match field(answer, 2, 4) {
                0 => Status::AddressSize(level),
                1 => Status::Translation(level),
                2 => Status::AccessFlag(level),
                3 => Status::Permission(level),
                4 => Status::ExternalAbort,
                5 => Status::ExternalAbortOnWalk(level),
                6 => Status::Alignment,
                _ => Status::Other,
            }
        },
    })
}

/// The `width`-bit field of the answer at bit `lo`; every field is narrower
/// than a byte.
#[inline]
const fn field(answer: u64, lo: u32, width: u32) -> u8 {
    let [low, ..] = (answer >> lo).to_le_bytes();
    low & ((1 << width) - 1)
}

/// Whether bit `i` of the answer is set.
#[inline]
const fn flag(answer: u64, i: u32) -> bool {
    field(answer, i, 1) == 1
}
