// SPDX-License-Identifier: GPL-3.0-or-later
//! The error type every Odo operation returns (mirrors `Odo.OdoError`).

/// Why an Odo operation was refused.  Every transition returns an explicit
/// result; there is no panic path for a guest-controlled input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OdoError {
    /// An address or length is not aligned to the required granule.
    Misaligned,
    /// A region is empty or its end overflows the address space.
    InvalidRange,
    /// A region overlaps one already present, or lies below it in a table that
    /// is sorted by address.
    Overlap,
    /// A fixed-capacity table is full.
    CapacityExhausted,
    /// No entry matches the request.
    NotFound,
}

impl OdoError {
    /// The stable wire discriminant (shared with the Lean model).
    #[inline]
    pub const fn code(self) -> u8 {
        match self {
            Self::Misaligned => 1,
            Self::InvalidRange => 2,
            Self::Overlap => 3,
            Self::CapacityExhausted => 4,
            Self::NotFound => 5,
        }
    }
}
