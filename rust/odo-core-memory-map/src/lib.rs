// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that resolves a guest's memory accesses,
//! `Odo.Core.MemoryMap`.
//!
//! A [`MemoryMap`] is a table of the guest's regions, sorted by address.  It is
//! also the monitor's device bus: a device's registers are a region like any
//! other.  The core decides, one line of the table at a time; this crate holds
//! the table and runs the loop that `Odo.Refinement.MemoryMap.find` states.
//! `access_eq_spec` and `buffer_eq_spec` there prove that the answers are those
//! of `Odo.Spec.MemoryMap`, for every table [`MemoryMap::add`] can build.
//!
//! An address or a length a guest chose comes in as [`Untrusted`], and what
//! comes out, a [`Place`] or a [`Buffer`], can be made nowhere else.  Code that
//! asks for one cannot be given a range that was not resolved.

#![no_std]

use odo_core_decode::Width;
use odo_types::{Ipa, OdoError};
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
        odo_core_map_access as access, odo_core_map_append as append, odo_core_map_buffer as buffer,
    };
}

/// What a region of the guest's address space is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// RAM the guest reads and writes.
    Ram,
    /// Memory the guest may only read.
    Rom,
    /// The registers of the emulated device with this index.
    Device(u32),
}

impl Use {
    /// The word the core takes.
    #[inline]
    const fn word(self) -> u64 {
        match self {
            Self::Ram => 0,
            Self::Rom => 1,
            // At most 2^32 + 1.
            #[allow(clippy::as_conversions)]
            Self::Device(index) => (index as u64).saturating_add(2),
        }
    }
}

/// Why an access was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// No region holds its first byte.
    Unmapped,
    /// It starts in a region and runs past that region's end.
    Straddles,
    /// The region's use does not allow it.
    NotAllowed,
    /// An access to a device register that is not aligned to its own width.
    Misaligned,
}

/// Where an accepted access fell: wholly inside one region that allows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    index: usize,
    offset: u64,
    used_for: Use,
}

impl Place {
    /// The region's position in the map.
    #[inline]
    pub const fn index(&self) -> usize {
        self.index
    }

    /// The access's distance from the region's base.
    #[inline]
    pub const fn offset(&self) -> u64 {
        self.offset
    }

    /// What the region is for: for a device, which one.
    #[inline]
    pub const fn used_for(&self) -> Use {
        self.used_for
    }
}

/// A range of guest RAM, wholly inside one region.
///
/// It is not `Clone`: code that is done with one gives it up.
#[derive(Debug, PartialEq, Eq)]
pub struct Buffer {
    index: usize,
    offset: u64,
    length: u64,
}

impl Buffer {
    /// The region's position in the map.
    #[inline]
    pub const fn index(&self) -> usize {
        self.index
    }

    /// The buffer's distance from the region's base.
    #[inline]
    pub const fn offset(&self) -> u64 {
        self.offset
    }

    /// Its length in bytes.
    #[inline]
    pub const fn length(&self) -> u64 {
        self.length
    }
}

/// One region.
#[derive(Clone, Copy, Debug)]
struct Line {
    base: u64,
    size: u64,
    used_for: Use,
}

/// A guest's address map, of at most `N` regions.
#[derive(Clone, Debug)]
pub struct MemoryMap<const N: usize> {
    lines: [Line; N],
    count: usize,
    /// The end of the last region.
    limit: u64,
}

impl<const N: usize> MemoryMap<N> {
    /// An empty map.
    pub const fn new() -> Self {
        // A search's word has 16 bits for a position.
        const { assert!(N < 1 << 16) }
        let line = Line {
            base: 0,
            size: 0,
            used_for: Use::Ram,
        };
        Self {
            lines: [line; N],
            count: 0,
            limit: 0,
        }
    }

    /// Adds a region above every one present.
    ///
    /// # Errors
    ///
    /// Why `Odo.Spec.MemoryMap.append` refuses it, or
    /// [`OdoError::CapacityExhausted`].
    pub fn add(&mut self, used_for: Use, base: Ipa, size: u64) -> Result<(), OdoError> {
        let base = base.raw();
        // The new end, or a refusal's code, which is less than a page.
        let limit = match words::append(self.limit, base, size) {
            1 => return Err(OdoError::Misaligned),
            2 => return Err(OdoError::InvalidRange),
            3 => return Err(OdoError::Overlap),
            limit => limit,
        };
        let line = self
            .lines
            .get_mut(self.count)
            .ok_or(OdoError::CapacityExhausted)?;
        *line = Line {
            base,
            size,
            used_for,
        };
        self.limit = limit;
        self.count = self.count.saturating_add(1);
        Ok(())
    }

    /// Resolves an access an instruction of the guest's made.
    ///
    /// # Errors
    ///
    /// Why `Odo.Spec.MemoryMap.resolve` refuses it.
    #[inline]
    pub fn access(
        &self,
        address: Untrusted<Ipa>,
        width: Width,
        write: bool,
    ) -> Result<Place, Refusal> {
        let access = match width {
            Width::Byte => 0,
            Width::Half => 1,
            Width::Word => 2,
            Width::Double => 3,
        } | if write { 4 } else { 0 };
        let (index, offset, line) = self.ask(open(address).raw(), |address, line| {
            words::access(address, line.base, line.size, line.used_for.word(), access)
        })?;
        Ok(Place {
            index,
            offset,
            used_for: line.used_for,
        })
    }

    /// Resolves a buffer the guest named, which must lie in one region of RAM.
    ///
    /// # Errors
    ///
    /// Why `Odo.Spec.MemoryMap.resolveRam` refuses it.
    #[inline]
    pub fn buffer(
        &self,
        address: Untrusted<Ipa>,
        length: Untrusted<u64>,
    ) -> Result<Buffer, Refusal> {
        let length = open(length);
        let (index, offset, _) = self.ask(open(address).raw(), |address, line| {
            words::buffer(address, line.base, line.size, line.used_for.word(), length)
        })?;
        Ok(Buffer {
            index,
            offset,
            length,
        })
    }

    /// Searches the table, then asks about the one region that can hold the
    /// address: the last to begin at or below it (`Refinement.MemoryMap.ask`).
    #[inline]
    fn ask(
        &self,
        address: u64,
        question: impl Fn(u64, &Line) -> u64,
    ) -> Result<(usize, u64, &Line), Refusal> {
        let lines = self.lines.get(..self.count).unwrap_or_default();
        let count = u64::try_from(lines.len()).unwrap_or(0);
        let mut search = linked::odo_core_map_search(count);
        while search >> 48 != 0 {
            let Some(line) = lines.get(position(search >> 32)) else {
                break;
            };
            search = linked::odo_core_map_narrow(search, line.base, address);
        }
        let index = position(search).checked_sub(1).ok_or(Refusal::Unmapped)?;
        let line = lines.get(index).ok_or(Refusal::Unmapped)?;
        match question(address, line) {
            0xffff_ffff_ffff_ffff => Err(Refusal::Unmapped),
            0xffff_ffff_ffff_fffe => Err(Refusal::Straddles),
            0xffff_ffff_ffff_fffd => Err(Refusal::NotAllowed),
            0xffff_ffff_ffff_fffc => Err(Refusal::Misaligned),
            offset => Ok((index, offset, line)),
        }
    }
}

impl<const N: usize> Default for MemoryMap<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// The position in the low 16 bits of a search's word.
#[inline]
fn position(word: u64) -> usize {
    let [low, high, ..] = word.to_le_bytes();
    usize::from(u16::from_le_bytes([low, high]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_full_map_takes_no_more_and_keeps_what_it_has() {
        let mut map = MemoryMap::<1>::new();
        assert_eq!(map.add(Use::Ram, Ipa::new(0x1000), 0x1000), Ok(()));
        assert_eq!(
            map.add(Use::Rom, Ipa::new(0x2000), 0x1000),
            Err(OdoError::CapacityExhausted)
        );
        let at = |a| Untrusted::new(Ipa::new(a));
        assert_eq!(
            map.access(at(0x2000), Width::Byte, false),
            Err(Refusal::Unmapped)
        );
        let buffer = map.buffer(at(0x1ff0), Untrusted::new(0x10)).unwrap();
        assert_eq!(
            (buffer.index(), buffer.offset(), buffer.length()),
            (0, 0xff0, 0x10)
        );
    }

    #[test]
    fn the_last_device_index_is_kept() {
        let mut map = MemoryMap::<1>::new();
        assert_eq!(map.add(Use::Device(u32::MAX), Ipa::new(0), 0x1000), Ok(()));
        let place = map.access(Untrusted::new(Ipa::new(8)), Width::Word, true);
        assert_eq!(place.map(|p| p.used_for()), Ok(Use::Device(u32::MAX)));
    }
}
