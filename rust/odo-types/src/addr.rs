// SPDX-License-Identifier: GPL-3.0-or-later
//! Guest addresses (mirror `Odo.Ipa`).

/// The stage-2 translation granule Odo maps guest memory with.
pub const PAGE_SIZE: u64 = 4096;

/// An intermediate physical address: a guest-physical address, before the
/// kernel's stage-2 translation turns it into a host physical one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Ipa(u64);

impl Ipa {
    /// Wraps a raw guest-physical address.
    #[inline]
    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    /// The raw guest-physical address.
    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }

    /// Whether the address is aligned to [`PAGE_SIZE`].
    #[inline]
    pub const fn is_page_aligned(self) -> bool {
        self.0.is_multiple_of(PAGE_SIZE)
    }

    /// `self + len`, or `None` when the sum leaves the 64-bit address space.
    #[inline]
    pub const fn checked_add(self, len: u64) -> Option<Self> {
        match self.0.checked_add(len) {
            Some(raw) => Some(Self(raw)),
            None => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alignment_and_overflow() {
        assert!(Ipa::new(0x4000_0000).is_page_aligned());
        assert!(!Ipa::new(0x4000_0001).is_page_aligned());
        assert_eq!(Ipa::new(u64::MAX).checked_add(1), None);
        assert_eq!(Ipa::new(1).checked_add(1), Some(Ipa::new(2)));
    }
}
