// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the vectors of the cores whose functions take and return words
//! (`tests/WordVectors.lean`).

use odo_core_bundle::words as bundle;
use odo_core_elf::words as elf;
use odo_core_message::words as message;

use crate::replay::Failure;

/// The words a vector gives; a function that takes fewer ignores the rest.
pub(crate) type Inputs = [u64; 7];

/// A core of this kind and what is asked of it.
pub(crate) struct Core {
    /// Its name.
    pub(crate) name: &'static str,
    /// The vectors this build's specification printed.
    vectors: &'static str,
    /// Fewer vectors than this means the generator lost some of its inputs.
    fewest: usize,
    /// Calls one of its functions.
    pub(crate) call: fn(function: u64, inputs: Inputs) -> Option<u64>,
    /// Inputs its `accept` accepts, whose instructions are counted.
    #[cfg_attr(not(target_os = "none"), allow(dead_code))]
    pub(crate) accepted: Inputs,
}

/// Every core of this kind.
pub(crate) const CORES: [Core; 3] = [
    Core {
        name: "elf",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/elf.vectors")),
        fewest: 33595,
        call: |function, [a, b, c, d, e, f, g]| match function {
            0 => Some(elf::segments(a, b, c, d, e, f, g)),
            1 => Some(elf::accept(a, b, c, d, e, f, g)),
            _ => None,
        },
        accepted: [0x1000, 0x9000, 0x5_0000_0001, 0x40, 0x2000, 0x800, 0x1234],
    },
    Core {
        name: "bundle",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/bundle.vectors")),
        fewest: 17982,
        call: |function, [a, b, c, d, e, f, _]| match function {
            0 => Some(bundle::items(a, b, c, d, e)),
            1 => Some(bundle::accept(a, b, c, d, e, f)),
            _ => None,
        },
        accepted: [0x60, 0x9000, 1, 0x1000, 0x1234, 0, 0],
    },
    Core {
        name: "message",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/message.vectors")),
        fewest: 66730,
        call: |function, [a, b, c, d, e, _, _]| match function {
            0 => Some(message::pack(a, b)),
            1 => Some(message::kind(a, b, c, d, e)),
            2 => Some(message::detail(a)),
            _ => None,
        },
        accepted: [4, 0x104_0000_0001, 0x900_0000, 0xffff_ffff, 0, 0, 0],
    },
];

impl Core {
    /// Compares `call` with the specification on every vector and returns how
    /// many there were.
    pub(crate) fn replay(
        &self,
        call: impl Fn(u64, Inputs) -> Option<u64>,
    ) -> Result<usize, Failure> {
        let mut count = 0;
        for line in self.vectors.lines() {
            let malformed = Failure::Malformed(count);
            let mut numbers = line.split(' ').map(str::parse::<u64>);
            let mut next = || numbers.next()?.ok();
            let function = next().ok_or(malformed)?;
            let mut inputs = [0; 7];
            for word in &mut inputs {
                *word = next().ok_or(malformed)?;
            }
            let expected = next().ok_or(malformed)?;
            if numbers.next().is_some() {
                return Err(malformed);
            }
            if call(function, inputs).ok_or(malformed)? != expected {
                return Err(Failure::DiffersAt(count));
            }
            count += 1;
        }
        if count < self.fewest {
            return Err(Failure::Malformed(count));
        }
        Ok(count)
    }
}
