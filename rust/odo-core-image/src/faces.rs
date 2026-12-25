// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the vectors that go through a core's whole Rust face: the core, and
//! the calls, loops and types around it (`tests/WholeElfVectors.lean`,
//! `WholeBundleVectors`, `WholePowerVectors`, `WholeKernelImageVectors`,
//! `WholeDeviceTreeVectors`, `WholeDistributorVectors`, `WholeTimerVectors` and
//! `WholeVirtioTransportVectors`).

use core::ptr;
use core::str::Split;

use odo_core_bundle::{Bundle, Kind};
use odo_core_decode::Width;
use odo_core_device_tree::{length, write, Guest, LONGEST};
use odo_core_distributor::{Distributor, Offer};
use odo_core_elf::{Permission, Program};
use odo_core_kernel_image::{place, Lengths, Refusal, HEADER_LENGTH};
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_power::{Call, Outcome, Processors};
use odo_core_system_register::TimerRegister;
use odo_core_timer::Timer;
use odo_core_virtio_transport::{Device, Effect, Transport};
use odo_types::{Ipa, Untrusted, VcpuId};

use crate::replay::Failure;

/// A core's Rust face and its replay.
pub(crate) struct Face {
    /// What is replayed.
    pub(crate) name: &'static str,
    /// Compares it with the specification on every vector and returns how many
    /// there were.
    pub(crate) replay: fn() -> Result<usize, Failure>,
}

/// Every face replayed here.
pub(crate) const FACES: [Face; 8] = [
    Face {
        name: "whole program files",
        replay: programs,
    },
    Face {
        name: "whole bundles",
        replay: bundles,
    },
    Face {
        name: "whole power calls",
        replay: power,
    },
    Face {
        name: "whole kernel placements",
        replay: placements,
    },
    Face {
        name: "whole device trees",
        replay: trees,
    },
    Face {
        name: "whole distributor runs",
        replay: distributors,
    },
    Face {
        name: "whole timer runs",
        replay: timers,
    },
    Face {
        name: "whole virtio transport runs",
        replay: transports,
    },
];

/// The numbers of a line.
struct Numbers<'a>(Split<'a, char>);

impl Numbers<'_> {
    /// The next one.
    fn next(&mut self) -> Option<u64> {
        self.0.next()?.parse().ok()
    }

    /// The next `N`.
    fn take<const N: usize>(&mut self) -> Option<[u64; N]> {
        let mut numbers = [0; N];
        for number in &mut numbers {
            *number = self.next()?;
        }
        Some(numbers)
    }

    /// The next one, as a position or a length.
    fn size(&mut self) -> Option<usize> {
        usize::try_from(self.next()?).ok()
    }

    /// The next one, as a processor.
    fn processor(&mut self) -> Option<VcpuId> {
        u32::try_from(self.next()?).ok().map(VcpuId::new)
    }

    /// The next one, as the width of an access in bytes.
    fn width(&mut self) -> Option<Width> {
        match self.next()? {
            1 => Some(Width::Byte),
            2 => Some(Width::Half),
            4 => Some(Width::Word),
            8 => Some(Width::Double),
            _ => None,
        }
    }

    /// Fills the start of `memory` with the words the line gives, and gives the
    /// part of it that the reader is to have.
    fn memory<'m>(&mut self, memory: &'m mut [u8]) -> Option<&'m [u8]> {
        let length = self.size()?;
        let words = self.size()?;
        memory.fill(0);
        for i in 0..words {
            let word = self.next()?.to_le_bytes();
            let start = i.checked_mul(word.len())?;
            memory
                .get_mut(start..)?
                .first_chunk_mut()
                .map(|bytes| *bytes = word)?;
        }
        memory.get(..length)
    }
}

/// Follows every line of `vectors`.  `agrees` says whether the answer to a line
/// is the specification's, or `None` if the line is malformed.
fn each(
    vectors: &str,
    fewest: usize,
    mut agrees: impl FnMut(&mut Numbers<'_>) -> Option<bool>,
) -> Result<usize, Failure> {
    let mut count = 0;
    for line in vectors.lines() {
        let mut numbers = Numbers(line.split(' '));
        if !agrees(&mut numbers).ok_or(Failure::Malformed(count))? {
            return Err(Failure::DiffersAt(count));
        }
        if numbers.0.next().is_some() {
            return Err(Failure::Malformed(count));
        }
        count += 1;
    }
    // The generator lost some.
    if count < fewest {
        return Err(Failure::Malformed(count));
    }
    Ok(count)
}

/// Whether `part` is the `length` bytes at `offset` of `whole`, and not a copy.
fn is_part(part: &[u8], whole: &[u8], offset: usize, length: usize) -> Option<bool> {
    let expected = whole.get(offset..offset.checked_add(length)?)?;
    Some(ptr::eq(part, expected))
}

/// Loads each program file.
fn programs() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholeelf.vectors"));
    let mut memory = [0; 2048];
    each(VECTORS, 2591, |line| {
        let file = line.memory(&mut memory)?;
        let answer = Program::new(file);
        if line.next()? == 0 {
            return Some(answer.is_err());
        }
        let [entry, count] = line.take()?;
        let Ok(program) = answer else {
            return Some(false);
        };
        let mut segments = program.segments();
        let mut agrees = program.entry == entry;
        for _ in 0..count {
            let [permission, address] = line.take()?;
            let (offset, length, bytes) = (line.size()?, line.size()?, line.next()?);
            let Some(segment) = segments.next() else {
                return Some(false);
            };
            let ours = match segment.permission {
                Permission::Read => 0,
                Permission::Execute => 1,
                Permission::Write => 2,
            };
            agrees &= (ours, segment.address, segment.bytes) == (permission, address, bytes)
                && is_part(segment.contents, file, offset, length)?;
        }
        Some(agrees && segments.next().is_none())
    })
}

/// Reads each bundle.
fn bundles() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholebundle.vectors"));
    let mut memory = [0; 0x4000];
    each(VECTORS, 1118, |line| {
        let memory = line.memory(&mut memory)?;
        let answer = Bundle::new(memory);
        if line.next()? == 0 {
            return Some(answer.is_err());
        }
        let count = line.next()?;
        let Ok(bundle) = answer else {
            return Some(false);
        };
        let mut items = bundle.items();
        let mut agrees = true;
        for _ in 0..count {
            let kind = line.next()?;
            let (offset, length) = (line.size()?, line.size()?);
            let Some(item) = items.next() else {
                return Some(false);
            };
            let ours = match item.kind {
                Kind::Component => 0,
                Kind::Guest => 1,
                Kind::Manifest => 2,
            };
            agrees &= ours == kind && is_part(item.contents, memory, offset, length)?;
        }
        Some(agrees && items.next().is_none())
    })
}

/// What an untrusted value is.  This program may not open one, so it asks for a
/// buffer of that length in `all`, a map of RAM that has room for nearly any.
fn read(all: &MemoryMap<1>, value: Untrusted<u64>) -> Option<u64> {
    let buffer = all.buffer(Untrusted::new(Ipa::new(0)), value).ok()?;
    Some(buffer.length())
}

/// Follows each guest's power calls.
fn power() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholepower.vectors"));
    let mut map = MemoryMap::<1>::new();
    map.add(Use::Ram, Ipa::new(0x4000_0000), 0x1_0000)
        .map_err(|_| Failure::Malformed(0))?;
    let mut all = MemoryMap::<1>::new();
    all.add(Use::Ram, Ipa::new(0), !0xfff)
        .map_err(|_| Failure::Malformed(0))?;
    let mut guest = Processors::new(1).map_err(|_| Failure::Malformed(0))?;
    each(VECTORS, 14207, |line| {
        match line.next()? {
            0 => guest = Processors::new(line.processor()?.raw()).ok()?,
            1 => {
                let caller = line.processor()?;
                let [x0, x1, x2, x3] = line.take()?.map(Untrusted::new);
                let outcome = guest.call(&map, caller, Call { x0, x1, x2, x3 });
                let ours = match outcome {
                    Outcome::Answer(value) => [0, value, 0, 0],
                    Outcome::Start {
                        target,
                        entry,
                        context,
                    } => [1, target.raw().into(), entry.raw(), read(&all, context)?],
                    Outcome::Suspend => [2, 0, 0, 0],
                    Outcome::Stop => [3, 0, 0, 0],
                    Outcome::Shutdown => [4, 0, 0, 0],
                    Outcome::Reset => [5, 0, 0, 0],
                };
                return Some(ours == line.take()?);
            }
            2 => guest.arrived(line.processor()?),
            3 => guest.woken(line.processor()?),
            _ => return None,
        }
        Some(true)
    })
}

/// Places each guest's images.
fn placements() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholekernelimage.vectors"));
    each(VECTORS, 17658, |line| {
        let [base, size, word1, word2, word7, kernel, initramfs, tree] = line.take()?;
        // Words that are not read hold what must not matter.
        let mut header = [0x99; HEADER_LENGTH];
        for (i, word) in [(1, word1), (2, word2), (7, word7)] {
            header
                .chunks_exact_mut(8)
                .nth(i)?
                .copy_from_slice(&word.to_le_bytes());
        }
        let lengths = Lengths {
            kernel,
            initramfs,
            tree,
        };
        let ours = match place(Ipa::new(base), size, &header, lengths) {
            Ok(l) => [1, l.kernel.raw(), l.initramfs.raw(), l.tree.raw()],
            Err(Refusal::NotAnImage) => [0, 0, 0, 0],
            Err(Refusal::NoSize) => [0, 1, 0, 0],
            Err(Refusal::Misaligned) => [0, 2, 0, 0],
            Err(Refusal::TreeTooLong) => [0, 3, 0, 0],
            Err(Refusal::DoesNotFit) => [0, 4, 0, 0],
        };
        Some(ours == line.take()?)
    })
}

/// Writes each guest's device tree.
fn trees() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholedevicetree.vectors"));
    let mut text = [0; 2048];
    each(VECTORS, 149, |line| {
        let [processors, ram_size, start, end] = line.take()?;
        let command_line = text.get_mut(..line.size()?)?;
        for byte in command_line.iter_mut() {
            *byte = u8::try_from(line.next()?).ok()?;
        }
        let guest = Guest {
            processors,
            ram_size,
            initramfs: Ipa::new(start)..Ipa::new(end),
            command_line,
        };
        let mut buffer = [0x99; LONGEST];
        let tree = write(&guest, &mut buffer);
        if line.next()? == 0 {
            return Some(tree.is_err());
        }
        let count = line.size()?;
        let Ok(tree) = tree else {
            return Some(false);
        };
        let (words, rest) = tree.as_chunks::<4>();
        let mut agrees = rest.is_empty()
            && words.len() == count
            && length(processors, command_line) == Ok(tree.len());
        for i in 0..count {
            let word = line.next()?;
            agrees &= words
                .get(i)
                .is_some_and(|bytes| u64::from(u32::from_be_bytes(*bytes)) == word);
        }
        Some(agrees)
    })
}

/// Follows each guest's use of its interrupt distributor.
fn distributors() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholedistributor.vectors"));
    // Eight processors' own banks and eight shared ones.
    type Largest = Distributor<16>;
    let mut guest = Largest::new(1, 32).map_err(|_| Failure::Malformed(0))?;
    let mut interrupts = 32;
    // What each processor holds, oldest first, and how many.
    let none = Offer {
        interrupt: 0,
        source: VcpuId::new(0),
        priority: 0,
    };
    let mut held = [([none; 6], 0_usize); 8];
    each(VECTORS, 18344, |line| {
        let kind = line.next()?;
        if kind == 0 {
            let processors = line.processor()?.raw();
            interrupts = u32::try_from(line.next()?).ok()?;
            guest = Largest::new(processors, interrupts).ok()?;
            held = [([none; 6], 0); 8];
            return Some(true);
        }
        let cpu = line.processor()?;
        if kind == 1 || kind == 2 {
            let offset = Untrusted::new(line.next()?);
            let width = line.width()?;
            let value = line.next()?;
            return Some(if kind == 1 {
                guest.read(cpu, offset, width) == Ok(value)
            } else {
                guest
                    .write(cpu, offset, width, Untrusted::new(value))
                    .is_ok()
            });
        }
        if kind == 6 || kind == 7 {
            let (offers, count) = held.get_mut(usize::try_from(cpu.raw()).ok()?)?;
            if kind == 6 {
                let answer = guest.next_offer(cpu, offers.get(..*count)?).ok()?;
                if line.next()? == 0 {
                    return Some(answer.is_none());
                }
                let offer = Offer {
                    interrupt: u32::try_from(line.next()?).ok()?,
                    source: line.processor()?,
                    priority: u8::try_from(line.next()?).ok()?,
                };
                *offers.get_mut(*count)? = offer;
                *count += 1;
                return Some(answer == Some(offer));
            }
            let place = count.checked_sub(line.size()?.checked_add(1)?)?;
            let back = guest.takes_back(cpu, offers.get(place)?).ok()?;
            if back {
                offers.get_mut(place..*count)?.rotate_left(1);
                *count -= 1;
            }
            return Some(back == (line.next()? == 1));
        }
        // An event of an interrupt that is not there is refused, and the reads that
        // follow show that nothing changed.
        let interrupt = u32::try_from(line.next()?).ok()?;
        let event = match kind {
            3 => guest.set_line(cpu, interrupt, line.next()? == 1),
            4 => guest.acknowledged(cpu, interrupt, line.processor()?),
            5 => guest.deactivated(cpu, interrupt),
            _ => return None,
        };
        Some(event.is_ok() == (interrupt < interrupts))
    })
}

/// Follows each guest's use of its physical timer.
fn timers() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholetimer.vectors"));
    const REGISTERS: [TimerRegister; 4] = [
        TimerRegister::Count,
        TimerRegister::Remaining,
        TimerRegister::Control,
        TimerRegister::Compare,
    ];
    let mut timer = Timer::new(0);
    each(VECTORS, 6086, |line| {
        match line.next()? {
            0 => timer = Timer::new(line.next()?),
            1 => {
                let register = *REGISTERS.get(line.size()?)?;
                let value = Untrusted::new(line.next()?);
                timer.write(register, value, line.next()?);
            }
            2 => {
                let system = line.next()?;
                let registers = line.take()?;
                let up = line.next()? == 1;
                let delay = if line.next()? == 1 {
                    Some(line.next()?)
                } else {
                    None
                };
                return Some(
                    REGISTERS.map(|register| timer.read(register, system)) == registers
                        && timer.line(system) == up
                        && timer.delay(system) == delay,
                );
            }
            _ => return None,
        }
        Some(true)
    })
}

/// Follows each driver's use of a device's registers.
fn transports() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholevirtiotransport.vectors"));
    let new = |id, vendor, offered, required, limits| {
        Transport::<3>::new(Device {
            id,
            vendor,
            offered,
            required,
            limits,
        })
    };
    let mut map = MemoryMap::<1>::new();
    let mut device = new(0, 0, 0, 0, [0; 3]);
    each(VECTORS, 39492, |line| {
        match line.next()? {
            0 => {
                let [base, size] = line.take()?;
                map = MemoryMap::new();
                map.add(Use::Ram, Ipa::new(base), size).ok()?;
                let mut short = || u32::try_from(line.next()?).ok();
                let (id, vendor) = (short()?, short()?);
                let [offered, required] = line.take()?;
                let mut limits = [0; 3];
                for limit in &mut limits {
                    *limit = u32::try_from(line.next()?).ok()?;
                }
                device = new(id, vendor, offered, required, limits);
            }
            1 => {
                let offset = Untrusted::new(line.next()?);
                let width = line.width()?;
                let value = Untrusted::new(line.next()?);
                let effect = device.write(&map, offset, width, value);
                let expected = match line.next()? {
                    0 => Effect::None,
                    1 => Effect::Reset,
                    2 => Effect::Start,
                    3 => Effect::Notify(line.size()?),
                    _ => return None,
                };
                return Some(effect == expected);
            }
            2 => {
                let offset = Untrusted::new(line.next()?);
                let width = line.width()?;
                return Some(device.read(offset, width) == line.next()?);
            }
            3 => match line.next()? {
                0 => device.used_buffer(),
                1 => device.configuration_changed(),
                2 => device.broken(),
                _ => return None,
            },
            4 => {
                let [up, features] = line.take()?;
                let mut agrees = (u64::from(device.line()), device.features()) == (up, features);
                for index in 0..3 {
                    let enabled = line.next()? == 1;
                    let queue = device.queue(index);
                    agrees &= queue.is_some() == enabled;
                    if enabled {
                        let expected: [u64; 4] = line.take()?;
                        agrees &= queue.is_some_and(|q| {
                            let areas = [q.descriptors, q.available, q.used].map(Ipa::raw);
                            let [table, available, used] = areas;
                            [q.size.into(), table, available, used] == expected
                        });
                    }
                }
                return Some(agrees);
            }
            _ => return None,
        }
        Some(true)
    })
}
