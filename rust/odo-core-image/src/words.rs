// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the vectors of the cores whose functions take and return words
//! (`tests/WordVectors.lean`).

use odo_core_bundle::words as bundle;
use odo_core_elf::words as elf;
use odo_core_exception::words as exception;
use odo_core_kernel_image::words as kernel_image;
use odo_core_manifest::words as manifest;
use odo_core_memory_map::words as map;
use odo_core_message::words as message;
use odo_core_power::words as power;
use odo_core_sha256::words as sha256;
use odo_core_system_register::words as system_register;

use crate::replay::Failure;

/// The words a vector gives, and zeros; a function ignores those it does not
/// take.
pub(crate) type Inputs = [u64; 11];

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
    /// Inputs for its function 1, whose instructions are counted.  Where that is
    /// `accept`, it accepts them.
    #[cfg_attr(not(target_os = "none"), allow(dead_code))]
    pub(crate) accepted: Inputs,
}

/// Every core of this kind.
pub(crate) const CORES: [Core; 10] = [
    Core {
        name: "elf",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/elf.vectors")),
        fewest: 33595,
        call: |function, [a, b, c, d, e, f, g, ..]| match function {
            0 => Some(elf::segments(a, b, c, d, e, f, g)),
            1 => Some(elf::accept(a, b, c, d, e, f, g)),
            _ => None,
        },
        accepted: [
            0x1000,
            0x9000,
            0x5_0000_0001,
            0x40,
            0x2000,
            0x800,
            0x1234,
            0,
            0,
            0,
            0,
        ],
    },
    Core {
        name: "bundle",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/bundle.vectors")),
        fewest: 17982,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(bundle::items(a, b, c, d, e)),
            1 => Some(bundle::accept(a, b, c, d, e, f)),
            _ => None,
        },
        accepted: [0x60, 0x9000, 1, 0x1000, 0x1234, 0, 0, 0, 0, 0, 0],
    },
    Core {
        name: "message",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/message.vectors")),
        fewest: 66730,
        call: |function, [a, b, c, d, e, ..]| match function {
            0 => Some(message::pack(a, b)),
            1 => Some(message::kind(a, b, c, d, e)),
            2 => Some(message::detail(a)),
            _ => None,
        },
        accepted: [
            4,
            0x104_0000_0001,
            0x900_0000,
            0xffff_ffff,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
    },
    Core {
        name: "manifest",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/manifest.vectors")),
        fewest: 39775,
        call: |function, [a, b, c, d, e, f, g, h, i, j, k]| match function {
            0 => Some(manifest::domain(a, b, c)),
            1 => Some(manifest::share(a, b, c, d, e, f, g, h, i, j, k)),
            2 => Some(manifest::flow(a, b, c, d)),
            3 => Some(manifest::image(a, b)),
            4 => Some(manifest::program(a, b, c, d, e, f, g, h, i)),
            5 => Some(manifest::machine(a, b, c, d, e, f)),
            6 => Some(manifest::vcpu(a, b, c, d, e, f, g)),
            7 => Some(manifest::region(a, b, c, d, e, f, g, h)),
            8 => Some(manifest::interrupt(a, b, c, d, e, f)),
            9 => Some(manifest::channel(a, b, c, d, e, f, g)),
            _ => None,
        },
        accepted: [0x102, 4, 3, 2, 3, 1, 0, 1, 2, 1, 1],
    },
    Core {
        name: "sha256",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/sha256.vectors")),
        fewest: 10808,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(sha256::add(a, b)),
            1 => Some(sha256::round(a, b, c, d, e, f)),
            2 => Some(sha256::expand(a, b, c, d, e)),
            3 => Some(sha256::input(a, b, c)),
            4 => Some(sha256::blocks(a)),
            5 => Some(sha256::initial(a)),
            6 => Some(sha256::output(a, b, c)),
            _ => None,
        },
        accepted: [1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0],
    },
    Core {
        name: "memory map",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/memorymap.vectors")),
        fewest: 14645,
        call: |function, [a, b, c, d, e, ..]| match function {
            0 => Some(map::append(a, b, c)),
            1 => Some(map::access(a, b, c, d, e)),
            2 => Some(map::buffer(a, b, c, d, e)),
            _ => None,
        },
        accepted: [0x4104, 0x4000, 0x1000, 2, 6, 0, 0, 0, 0, 0, 0],
    },
    Core {
        name: "exception",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/exception.vectors")),
        fewest: 7074,
        call: |function, [a, b, c, ..]| match function {
            0 => Some(exception::vector(a, b)),
            1 => Some(exception::syndrome(a, b, c)),
            2 => Some(exception::status(a, b)),
            _ => None,
        },
        accepted: [1, 0x9000_0046, 5, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    Core {
        name: "system register",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/systemregister.vectors")),
        fewest: 7606,
        call: |function, [a, b, ..]| match function {
            0 => Some(system_register::view(a, b)),
            1 => Some(system_register::classify(a)),
            _ => None,
        },
        // No rule covers it, so every comparison is made.
        accepted: [0x6230_e419, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    Core {
        name: "power",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/power.vectors")),
        fewest: 18352,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(power::argument(a, b)),
            1 => Some(power::outcome(a, b, c, d, e, f)),
            2 => Some(power::next(a, b, c, d, e)),
            3 => Some(power::resumed(a, b, c, d)),
            4 => Some(power::starts(a)),
            _ => None,
        },
        // `PSCI_FEATURES` of a call that is not there.
        accepted: [0x8400_000a, 0x8400_0007, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    },
    Core {
        name: "kernel image",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/kernelimage.vectors")),
        fewest: 12814,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(kernel_image::initramfs(a, b, c, d, e, f)),
            1 => Some(kernel_image::kernel(a, b, c, d, e, f)),
            2 => Some(kernel_image::tree(a, b, c, d, e, f)),
            _ => None,
        },
        accepted: [
            0x4010_0000,
            0x1000_0000,
            0x8_0000,
            0x200_0000,
            0x644d_5241,
            0x1ff_0000,
            0,
            0,
            0,
            0,
            0,
        ],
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
            let mut inputs = [0; 11];
            let mut expected = next().ok_or(malformed)?;
            for word in &mut inputs {
                let Some(after) = next() else { break };
                *word = expected;
                expected = after;
            }
            if next().is_some() {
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
