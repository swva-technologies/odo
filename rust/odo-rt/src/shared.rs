// SPDX-License-Identifier: GPL-3.0-or-later
//! Memory that another protection domain, or a guest, can write at any time.
//!
//! [`SharedRegion`] is the one way Odo reads and writes such memory.
//!
//! - Every access is one volatile access of one word.  The compiler neither
//!   repeats, merges nor removes it, so a value is read once and then checked,
//!   and the other side cannot change it in between.
//! - No Rust reference to the memory ever exists, because the compiler may
//!   assume that what a reference points at does not change by itself.
//! - What is read is `Untrusted`: only a proved core can look inside.
//! - An offset outside the region, or not aligned for the word, is refused.
//!
//! `scripts/check_unsafe_census.py` holds `unsafe` on pointers to this file.

#![allow(unsafe_code)]
#![allow(clippy::disallowed_methods)]

use core::fmt;
use core::ptr::NonNull;
use core::sync::atomic::{fence, Ordering};

use odo_types::{OdoError, Untrusted};

mod sealed {
    pub trait Sealed {}
}

/// A word one access moves: `u8`, `u16`, `u32` or `u64`.  Every bit pattern
/// is a value of each, and the processor reads and writes each in one access.
pub trait Word: sealed::Sealed + Copy {}

macro_rules! words {
    ($($word:ty),*) => {$(
        impl sealed::Sealed for $word {}
        impl Word for $word {}
    )*};
}
words!(u8, u16, u32, u64);

/// A run of shared memory mapped into this component.
///
/// It can be neither copied nor sent to another thread.
pub struct SharedRegion {
    base: NonNull<u8>,
    bytes: usize,
}

impl SharedRegion {
    /// Takes charge of the `bytes` bytes at `base`.
    ///
    /// # Errors
    ///
    /// [`OdoError::Misaligned`] if `base` is not a multiple of eight, and
    /// [`OdoError::InvalidRange`] if the run is empty, passes the end of the
    /// address space or is longer than `isize::MAX`.
    ///
    /// # Safety
    ///
    /// For as long as the program runs, the bytes stay mapped readable and
    /// writable as normal memory, and this program reaches them only through
    /// the value returned.  Other domains may write them at any time.
    pub unsafe fn new(base: NonNull<u8>, bytes: usize) -> Result<Self, OdoError> {
        if base.align_offset(align_of::<u64>()) != 0 {
            return Err(OdoError::Misaligned);
        }
        if bytes == 0 || isize::try_from(bytes).is_err() || base.addr().checked_add(bytes).is_none()
        {
            return Err(OdoError::InvalidRange);
        }
        Ok(Self { base, bytes })
    }

    /// The region's length in bytes.
    #[inline]
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// Reads the word at `offset`.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if the word is not inside the region, and
    /// [`OdoError::Misaligned`] if `offset` is not a multiple of its size.
    #[inline]
    pub fn read<T: Word>(&self, offset: usize) -> Result<Untrusted<T>, OdoError> {
        let word = self.word::<T>(offset)?;
        // SAFETY: `word` checked that the pointer is aligned and that all of
        // the word is inside the region, which `new`'s caller promised is
        // mapped.  A `Word` has no invalid bit pattern.
        Ok(Untrusted::new(unsafe { word.read_volatile() }))
    }

    /// Writes the word at `offset`.
    ///
    /// # Errors
    ///
    /// As for [`SharedRegion::read`]; nothing is written.
    #[inline]
    pub fn write<T: Word>(&mut self, offset: usize, value: T) -> Result<(), OdoError> {
        let word = self.word::<T>(offset)?;
        // SAFETY: as for the read above, and the region is mapped writable.
        // No reference to the bytes exists for this write to break.
        unsafe { word.write_volatile(value) };
        Ok(())
    }

    /// Reads the word at `offset`; every later access sees at least what the
    /// other side had written before it wrote this word with a release.
    ///
    /// # Errors
    ///
    /// As for [`SharedRegion::read`].
    #[inline]
    pub fn read_acquire<T: Word>(&self, offset: usize) -> Result<Untrusted<T>, OdoError> {
        let value = self.read(offset)?;
        fence(Ordering::Acquire);
        Ok(value)
    }

    /// Writes the word at `offset`; whoever reads it with an acquire then sees
    /// every write made before this one.
    ///
    /// # Errors
    ///
    /// As for [`SharedRegion::write`].
    #[inline]
    pub fn write_release<T: Word>(&mut self, offset: usize, value: T) -> Result<(), OdoError> {
        fence(Ordering::Release);
        self.write(offset, value)
    }

    /// The address of the word at `offset`, if all of it is in the region.
    #[inline]
    fn word<T: Word>(&self, offset: usize) -> Result<NonNull<T>, OdoError> {
        let end = offset
            .checked_add(size_of::<T>())
            .ok_or(OdoError::InvalidRange)?;
        if end > self.bytes {
            return Err(OdoError::InvalidRange);
        }
        if !offset.is_multiple_of(size_of::<T>()) {
            return Err(OdoError::Misaligned);
        }
        // SAFETY: `offset` is less than the region's length, which `new`
        // bounded by `isize::MAX` and by the end of the address space.
        Ok(unsafe { self.base.byte_add(offset) }.cast())
    }
}

impl fmt::Debug for SharedRegion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SharedRegion({} bytes)", self.bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use odo_core_decode::decode;

    /// A data abort at translation level 3, on a 4-byte read into register 5.
    const SYNDROME: u64 = 0x9385_0007;

    fn region(memory: &mut [u64]) -> SharedRegion {
        let bytes = size_of_val(memory);
        let base = NonNull::new(memory.as_mut_ptr().cast()).unwrap();
        // SAFETY: the memory is mapped for the whole test, which looks at it
        // again only once it has finished with the region.
        unsafe { SharedRegion::new(base, bytes) }.unwrap()
    }

    #[test]
    #[cfg_attr(miri, ignore = "Miri cannot call the linked core that looks at a word")]
    fn a_word_read_is_the_word_in_memory() {
        let mut memory = [0, SYNDROME];
        let shared = region(&mut memory);
        let direct = decode(Untrusted::new(SYNDROME));
        assert!(direct.is_some());
        assert_eq!(decode(shared.read(8).unwrap()), direct);
        assert_eq!(decode(shared.read_acquire(8).unwrap()), direct);
        assert_eq!(decode(shared.read(0).unwrap()), None);
    }

    #[test]
    fn every_aligned_word_of_the_region_can_be_read_and_no_other() {
        fn readable<T: Word>(shared: &SharedRegion) -> usize {
            (0..=shared.bytes())
                .filter(|&offset| {
                    let read = shared.read::<T>(offset).is_ok();
                    assert_eq!(shared.read_acquire::<T>(offset).is_ok(), read);
                    assert!(!read || offset.is_multiple_of(size_of::<T>()));
                    read
                })
                .count()
        }
        let mut memory = [0; 3];
        let shared = region(&mut memory);
        assert_eq!(readable::<u8>(&shared), 24);
        assert_eq!(readable::<u16>(&shared), 12);
        assert_eq!(readable::<u32>(&shared), 6);
        assert_eq!(readable::<u64>(&shared), 3);
    }

    #[test]
    fn a_write_changes_its_own_word_and_nothing_else() {
        let mut memory = [0; 3];
        let mut shared = region(&mut memory);
        shared.write(1, 0x11_u8).unwrap();
        shared.write(6, 0x2222_u16).unwrap();
        shared.write(12, 0x3333_3333_u32).unwrap();
        shared.write_release(16, 0x4444_4444_4444_4444_u64).unwrap();
        let expected = [
            0x2222_0000_0000_1100,
            0x3333_3333 << 32,
            0x4444_4444_4444_4444,
        ];
        assert_eq!(memory.map(u64::to_le), expected);
    }

    #[test]
    fn an_access_outside_the_region_is_refused() {
        let mut memory = [0; 2];
        let mut shared = region(&mut memory);
        assert_eq!(shared.bytes(), 16);
        for offset in [16, 9, usize::MAX, usize::MAX - 7] {
            assert_eq!(shared.write(offset, 1_u64), Err(OdoError::InvalidRange));
            assert!(shared.read::<u64>(offset).is_err());
        }
        assert_eq!(shared.write(4, 1_u64), Err(OdoError::Misaligned));
        assert_eq!(shared.write(16, 1_u8), Err(OdoError::InvalidRange));
        assert_eq!(memory, [0; 2]);
    }

    #[test]
    fn a_region_that_is_empty_misaligned_or_too_long_is_refused() {
        let mut memory = [0_u64; 2];
        let base = NonNull::new(memory.as_mut_ptr().cast::<u8>()).unwrap();
        // SAFETY: no region is made, so no access follows.
        let new = |base, bytes| unsafe { SharedRegion::new(base, bytes) }.map(drop);
        assert_eq!(new(base, 0), Err(OdoError::InvalidRange));
        assert_eq!(new(base, usize::MAX), Err(OdoError::InvalidRange));
        let odd = NonNull::new(memory.as_mut_ptr().cast::<u8>().wrapping_add(1)).unwrap();
        assert_eq!(new(odd, 8), Err(OdoError::Misaligned));
    }
}
