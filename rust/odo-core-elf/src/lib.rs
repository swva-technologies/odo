// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that accepts a component's ELF file,
//! `Odo.Core.Elf`.
//!
//! `Odo.Spec.Elf` states which files are accepted.  The core decides, one
//! header at a time; this crate reads the words out of the file and runs the
//! loop that `Odo.Refinement.Elf.scan_eq_spec` is about.  By
//! `Odo.Spec.Elf.scan_sound`, the segments of a [`Program`] lie inside its
//! file, share no page, and are never both writable and executable.

#![no_std]

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's two functions on plain words, for the replay of the
/// specification's vectors.
pub mod words {
    pub use super::linked::{odo_core_elf_accept as accept, odo_core_elf_segments as segments};
}

/// The size of the file header, where the program headers start.
const FILE_HEADER: usize = 64;
/// The size of a program header.
const PROGRAM_HEADER: usize = 56;
/// The first address a segment may have.
const FIRST_ADDRESS: u64 = 0x1000;

/// The file is not one that Odo loads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;

/// What a program may do with a segment's memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Permission {
    /// Read.
    Read,
    /// Read and execute.
    Execute,
    /// Read and write.
    Write,
}

/// A segment to load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment<'a> {
    /// What the program may do with it.
    pub permission: Permission,
    /// Its first address, the start of a page.
    pub address: u64,
    /// The bytes it starts with; the rest of its memory is zero.
    pub contents: &'a [u8],
    /// How many bytes of memory it fills.
    pub bytes: u64,
}

/// A file every segment of which was accepted.
#[derive(Clone, Copy, Debug)]
pub struct Program<'a> {
    file: &'a [u8],
    /// Where the program starts.  A wrong value makes the program fault, and
    /// nothing else.
    pub entry: u64,
    count: u64,
}

impl<'a> Program<'a> {
    /// Accepts or refuses a whole file.
    ///
    /// # Errors
    ///
    /// [`Refused`] if `Odo.Spec.Elf` refuses it.
    pub fn new(file: &'a [u8]) -> Result<Self, Refused> {
        let at = |offset| word(file, offset).ok_or(Refused);
        let length = u64::try_from(file.len()).map_err(|_| Refused)?;
        let count = words::segments(at(0)?, at(8)?, at(16)?, at(32)?, at(48)?, at(56)?, length);
        if count == 0 {
            return Err(Refused);
        }
        let program = Self {
            file,
            entry: at(24)?,
            count,
        };
        let mut segments = program.segments();
        segments.by_ref().for_each(drop);
        if segments.left == 0 {
            Ok(program)
        } else {
            Err(Refused)
        }
    }

    /// The segments, in ascending order of address.
    pub fn segments(&self) -> Segments<'a> {
        Segments {
            file: self.file,
            header: FILE_HEADER,
            left: self.count,
            lowest: FIRST_ADDRESS,
        }
    }
}

/// Iterates over a program's segments.
#[derive(Debug)]
pub struct Segments<'a> {
    file: &'a [u8],
    header: usize,
    left: u64,
    lowest: u64,
}

impl<'a> Iterator for Segments<'a> {
    type Item = Segment<'a>;

    /// Stops early, with `left` not 0, at a segment that is refused.
    fn next(&mut self) -> Option<Segment<'a>> {
        let left = self.left.checked_sub(1)?;
        let at = |offset| word(self.file, self.header.checked_add(offset)?);
        let [kind, offset, address, file_bytes, bytes] =
            [at(0)?, at(8)?, at(16)?, at(32)?, at(40)?];
        let length = u64::try_from(self.file.len()).ok()?;
        let next = words::accept(
            self.lowest,
            length,
            kind,
            offset,
            address,
            file_bytes,
            bytes,
        );
        if next == 0 {
            return None;
        }
        // The core accepted `kind`, so it is one of three values, and these
        // two bits tell them apart.
        let permission = match (kind & (1 << 32) != 0, kind & (1 << 33) != 0) {
            (true, _) => Permission::Execute,
            (false, true) => Permission::Write,
            (false, false) => Permission::Read,
        };
        let start = usize::try_from(offset).ok()?;
        let end = start.checked_add(usize::try_from(file_bytes).ok()?)?;
        let contents = self.file.get(start..end)?;
        self.header = self.header.checked_add(PROGRAM_HEADER)?;
        self.lowest = next;
        self.left = left;
        Some(Segment {
            permission,
            address,
            contents,
            bytes,
        })
    }
}

/// The little-endian word at `offset`.
fn word(file: &[u8], offset: usize) -> Option<u64> {
    let bytes = file.get(offset..)?.first_chunk()?;
    Some(u64::from_le_bytes(*bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    const R: u64 = 0x4_0000_0001;
    const RX: u64 = 0x5_0000_0001;
    const RW: u64 = 0x6_0000_0001;

    /// A file of 512 bytes with these segments: kind, offset, address, bytes
    /// in the file and bytes in memory.
    fn file(segments: &[[u64; 5]]) -> [u8; 512] {
        let mut words = [0_u64; 64];
        words[..8].copy_from_slice(&[
            0x0001_0102_464c_457f,
            0,
            0x0000_0001_00b7_0002,
            0x20_1000,
            64,
            0,
            0x0038_0040_0000_0000,
            u64::try_from(segments.len()).unwrap(),
        ]);
        for (header, [kind, offset, address, file_bytes, bytes]) in
            words[8..].chunks_exact_mut(7).zip(segments)
        {
            header[..6].copy_from_slice(&[*kind, *offset, *address, 0, *file_bytes, *bytes]);
        }
        let mut out = [0; 512];
        for (bytes, word) in out.chunks_exact_mut(8).zip(words) {
            bytes.copy_from_slice(&word.to_le_bytes());
        }
        out
    }

    #[test]
    fn an_accepted_file_gives_its_segments_in_order() {
        let mut f = file(&[
            [RW, 0, 0x20_0000, 0, 0x1000],
            [RX, 500, 0x20_1000, 12, 12],
            [R, 0, 0x20_3000, 1, 1],
        ]);
        f[500..].copy_from_slice(b"instructions");
        let program = Program::new(&f).unwrap();
        assert_eq!(program.entry, 0x20_1000);
        let mut segments = program.segments();
        let stack = segments.next().unwrap();
        assert_eq!(stack.permission, Permission::Write);
        assert_eq!((stack.contents, stack.bytes), (&[][..], 0x1000));
        let code = segments.next().unwrap();
        assert_eq!(code.permission, Permission::Execute);
        assert_eq!(
            (code.contents, code.address),
            (&b"instructions"[..], 0x20_1000)
        );
        assert_eq!(segments.next().unwrap().permission, Permission::Read);
        assert_eq!(segments.next(), None);
    }

    #[test]
    fn a_file_with_one_bad_segment_is_refused_whole() {
        let good = [R, 0, 0x20_0000, 1, 0x1001];
        for bad in [
            [R, 0, 0x20_1000, 1, 1],
            [R, 0, 0x20_0000, 1, 1],
            [R, 512, 0x20_2000, 1, 1],
            [0x7_0000_0001, 0, 0x20_2000, 1, 1],
        ] {
            assert_eq!(Program::new(&file(&[good, bad])).unwrap_err(), Refused);
        }
        assert!(Program::new(&file(&[good, [R, 511, 0x20_2000, 1, 1]])).is_ok());
    }

    #[test]
    fn every_truncation_is_refused() {
        let f = file(&[[RX, 0, 0x20_0000, 512, 512]]);
        assert!(Program::new(&f).is_ok());
        for length in 0..f.len() {
            assert!(Program::new(&f[..length]).is_err(), "{length}");
        }
    }
}
