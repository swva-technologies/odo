// SPDX-License-Identifier: GPL-3.0-or-later
//! The same decoder written directly in Rust, only to measure the linked core
//! against.  No component uses it.

use odo_core_decode::{Access, DataAbort, Status, Width};

/// Decodes a syndrome register as `Odo.Spec.Decode` does.
#[inline]
pub(crate) fn decode(esr: u64) -> Option<DataAbort> {
    if field(esr, 26, 6) != 0x24 {
        return None;
    }
    let level = field(esr, 0, 2);
    Some(DataAbort {
        access: (field(esr, 24, 1) == 1).then(|| Access {
            width: match field(esr, 22, 2) {
                0 => Width::Byte,
                1 => Width::Half,
                2 => Width::Word,
                _ => Width::Double,
            },
            sign_extend: field(esr, 21, 1) == 1,
            register: field(esr, 16, 5),
            wide: field(esr, 15, 1) == 1,
            ordered: field(esr, 14, 1) == 1,
        }),
        write: field(esr, 6, 1) == 1,
        on_guest_walk: field(esr, 7, 1) == 1,
        cache_maintenance: field(esr, 8, 1) == 1,
        status: match field(esr, 0, 6) {
            0x00..=0x03 => Status::AddressSize(level),
            0x04..=0x07 => Status::Translation(level),
            0x08..=0x0b => Status::AccessFlag(level),
            0x0c..=0x0f => Status::Permission(level),
            0x10 => Status::ExternalAbort,
            0x14..=0x17 => Status::ExternalAbortOnWalk(level),
            0x21 => Status::Alignment,
            _ => Status::Other,
        },
    })
}

/// The `width`-bit field at bit `lo`; every field is narrower than a byte.
#[inline]
const fn field(esr: u64, lo: u32, width: u32) -> u8 {
    let [low, ..] = (esr >> lo).to_le_bytes();
    low & ((1 << width) - 1)
}
