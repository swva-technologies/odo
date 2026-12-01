// SPDX-License-Identifier: GPL-3.0-or-later
//! The guest-physical memory map of one VM.
//!
//! This is a *proved core*: a pure, allocation-free, `no_std` crate whose
//! behaviour is specified in Lean.  The correspondence is:
//!
//! | Rust                          | Lean                                   |
//! |-------------------------------|----------------------------------------|
//! | [`Region::new`]               | `Odo.Spec.GuestMem.Region.mk?`         |
//! | [`GuestMemMap::insert`]       | `Odo.Extracted.GuestMem.insert`        |
//! | [`GuestMemMap::lookup`]       | `Odo.Extracted.GuestMem.lookup`        |
//!
//! `Odo.Refinement.GuestMem` proves the extracted model refines the
//! specification, and `Odo.Spec.GuestMem.insert_preserves_disjoint` proves
//! that a successful insert keeps every pair of regions disjoint.  Both
//! implementations are executed against the one shared fixture,
//! `tests/fixtures/guestmem_conformance.txt`, so neither side can drift.
//!
//! # Safety
//!
//! No `unsafe` code (`#![forbid(unsafe_code)]`).

#![no_std]
#![forbid(unsafe_code)]

use odo_types::{Ipa, OdoError, PAGE_SIZE};

/// A non-empty, page-aligned range of guest-physical memory,
/// `[base, base + len)`, whose end does not overflow the address space.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    base: Ipa,
    len: u64,
}

impl Region {
    /// Validates and builds a region.  The checks run in the order the Lean
    /// specification fixes: empty, then alignment, then overflow.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] for an empty or overflowing region;
    /// [`OdoError::Misaligned`] for a base or length off the page granule.
    pub const fn new(base: Ipa, len: u64) -> Result<Self, OdoError> {
        if len == 0 {
            return Err(OdoError::InvalidRange);
        }
        if !base.is_page_aligned() || !len.is_multiple_of(PAGE_SIZE) {
            return Err(OdoError::Misaligned);
        }
        if base.checked_add(len).is_none() {
            return Err(OdoError::InvalidRange);
        }
        Ok(Self { base, len })
    }

    /// First address of the region.
    #[inline]
    pub const fn base(&self) -> Ipa {
        self.base
    }

    /// Length in bytes (never zero).
    #[inline]
    pub const fn size(&self) -> u64 {
        self.len
    }

    /// One past the last address.  Cannot overflow: [`Region::new`]
    /// refused every region whose end does.
    #[inline]
    pub const fn end(&self) -> u64 {
        self.base.raw() + self.len
    }

    /// Whether `ipa` falls inside the region.
    #[inline]
    pub const fn contains(&self, ipa: Ipa) -> bool {
        self.base.raw() <= ipa.raw() && ipa.raw() < self.end()
    }

    /// Whether the two regions share at least one address.
    #[inline]
    pub const fn overlaps(&self, other: &Region) -> bool {
        self.base.raw() < other.end() && other.base.raw() < self.end()
    }
}

/// A fixed-capacity, insertion-ordered map of pairwise-disjoint regions.
/// Holds at most `N` regions and never allocates.
#[derive(Clone, Debug)]
pub struct GuestMemMap<const N: usize> {
    slots: [Option<Region>; N],
    count: usize,
}

impl<const N: usize> Default for GuestMemMap<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> GuestMemMap<N> {
    /// The empty map.
    pub const fn new() -> Self {
        Self {
            slots: [None; N],
            count: 0,
        }
    }

    /// Number of regions present.
    #[inline]
    pub const fn len(&self) -> usize {
        self.count
    }

    /// Whether no region is present.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The regions, in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = &Region> {
        self.slots.iter().take(self.count).flatten()
    }

    /// Appends `region` if it is disjoint from every region present.
    ///
    /// # Errors
    ///
    /// [`OdoError::Overlap`] if it intersects a present region;
    /// [`OdoError::CapacityExhausted`] if the map already holds `N`.
    pub fn insert(&mut self, region: Region) -> Result<usize, OdoError> {
        if self.iter().any(|r| r.overlaps(&region)) {
            return Err(OdoError::Overlap);
        }
        let index = self.count;
        let slot = self
            .slots
            .get_mut(index)
            .ok_or(OdoError::CapacityExhausted)?;
        *slot = Some(region);
        self.count = index.checked_add(1).ok_or(OdoError::CapacityExhausted)?;
        Ok(index)
    }

    /// Index of the region containing `ipa`, if any.  At most one region
    /// can match, since the regions are pairwise disjoint.
    pub fn lookup(&self, ipa: Ipa) -> Option<usize> {
        self.iter().position(|r| r.contains(ipa))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn region(base: u64, len: u64) -> Region {
        Region::new(Ipa::new(base), len).unwrap()
    }

    #[test]
    fn region_validation_order() {
        assert_eq!(Region::new(Ipa::new(1), 0), Err(OdoError::InvalidRange));
        assert_eq!(Region::new(Ipa::new(1), 4096), Err(OdoError::Misaligned));
        assert_eq!(
            Region::new(Ipa::new(0xFFFF_FFFF_FFFF_F000), 8192),
            Err(OdoError::InvalidRange)
        );
    }

    #[test]
    fn insert_and_lookup() {
        let mut map: GuestMemMap<2> = GuestMemMap::new();
        assert_eq!(map.insert(region(0x1000, 0x2000)), Ok(0));
        assert_eq!(map.insert(region(0x2000, 0x1000)), Err(OdoError::Overlap));
        assert_eq!(map.insert(region(0x3000, 0x1000)), Ok(1));
        assert_eq!(
            map.insert(region(0x8000, 0x1000)),
            Err(OdoError::CapacityExhausted)
        );
        assert_eq!(map.lookup(Ipa::new(0x2FFF)), Some(0));
        assert_eq!(map.lookup(Ipa::new(0x3000)), Some(1));
        assert_eq!(map.lookup(Ipa::new(0x4000)), None);
    }
}
