// SPDX-License-Identifier: MIT
//! Replays the vectors that go through a core's whole Rust face: the core, and
//! the calls, loops and types around it (`tests/WholeElfVectors.lean`,
//! `WholeBundleVectors`, `WholePowerVectors`, `WholeKernelImageVectors`,
//! `WholeKernelLoadVectors`, `WholeDeviceTreeVectors`, `WholeDistributorVectors`,
//! `WholeTimerVectors`, `WholeVirtioTransportVectors`, `WholeVirtqueueVectors`,
//! `WholeWindowsVectors`, `WholeDisplayVectors`, `WholeFocusVectors`,
//! `WholeVirtioInputVectors`, `WholeSwitchVectors`, `WholeAllowanceVectors`, `WholeLifecycleVectors`,
//! `WholeExtentVectors`, `WholeSocketVectors` and `WholeMultiplexerVectors`).

use core::ptr;
use core::str::Split;

use odo_core_allowance::{Allowance, Rate};
use odo_core_bundle::{Bundle, Kind};
use odo_core_decode::Width;
use odo_core_device_tree::{length, write, Devices, Guest, LONGEST};
use odo_core_display::{self as display, Display, Request};
use odo_core_distributor::{Distributor, Offer};
use odo_core_elf::{Permission, Program};
use odo_core_extent::{Changes, Extent, Extents};
use odo_core_focus::{Keys, Listener, Said, Seat};
use odo_core_kernel_image::{place, Lengths, Refusal, HEADER_LENGTH};
use odo_core_lifecycle::{Action, End, Event as Happens, Lifecycle};
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_multiplexer::Screen;
use odo_core_power::{Call, Outcome, Processors};
use odo_core_socket::{Header, Verdict, HEADER};
use odo_core_switch::{Port, Switch};
use odo_core_system_register::TimerRegister;
use odo_core_timer::Timer;
use odo_core_virtio_input::{self as input, Event};
use odo_core_virtio_transport::{Device, Effect, Transport};
use odo_core_virtqueue::{Chain, Rings, Virtqueue};
use odo_core_watchdog::Watchdog;
use odo_core_windows::{Desk, Owner, Place};
use odo_kernel_loader::{load, Beside, Work};
use odo_types::{Ipa, LinkAddress, Untrusted, VcpuId, VmId};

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
pub(crate) const FACES: [Face; 21] = [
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
        name: "whole kernel loads",
        replay: loads,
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
    Face {
        name: "whole virtqueue runs",
        replay: queues,
    },
    Face {
        name: "whole desks",
        replay: desks,
    },
    Face {
        name: "whole displays",
        replay: displays,
    },
    Face {
        name: "whole seats",
        replay: seats,
    },
    Face {
        name: "whole terminals",
        replay: terminals,
    },
    Face {
        name: "whole input devices",
        replay: input_devices,
    },
    Face {
        name: "whole switches",
        replay: switches,
    },
    Face {
        name: "whole allowances",
        replay: allowances,
    },
    Face {
        name: "whole watchdogs",
        replay: watchdogs,
    },
    Face {
        name: "whole lives",
        replay: lives,
    },
    Face {
        name: "whole disks",
        replay: disks,
    },
    Face {
        name: "whole packets",
        replay: packets,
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

    /// The next one, in fewer bits.
    fn short<T: TryFrom<u64>>(&mut self) -> Option<T> {
        self.next()?.try_into().ok()
    }

    /// The next one, as a position or a length.
    fn size(&mut self) -> Option<usize> {
        usize::try_from(self.next()?).ok()
    }

    /// The next one, as a processor.
    fn processor(&mut self) -> Option<VcpuId> {
        u32::try_from(self.next()?).ok().map(VcpuId::new)
    }

    /// The next one, as a machine.
    fn machine(&mut self) -> Option<VmId> {
        u32::try_from(self.next()?).ok().map(VmId::new)
    }

    /// The next four, as where a picture is.
    fn place(&mut self) -> Option<Place> {
        let [x, y, width, height] = self.take()?;
        Some(Place {
            x,
            y,
            width,
            height,
        })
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

/// The bytes before and after each memory that loading a kernel may write to.
const GUARD: usize = 64;

/// What memory holds before a kernel is loaded.  Neighbours differ.
fn unwritten(at: usize) -> u8 {
    at.to_le_bytes()[0].wrapping_mul(37) ^ 0x5a
}

/// Whether `memory`, which begins `at` bytes into the whole, is as it was.
fn is_unwritten(memory: &[u8], at: usize) -> bool {
    memory
        .iter()
        .zip(at..)
        .all(|(byte, at)| *byte == unwritten(at))
}

/// The refusal's code in the vectors.
fn code(refusal: odo_kernel_loader::Refusal) -> u64 {
    use lean_gz::Refusal as Gzip;
    use odo_kernel_loader::Refusal as Load;
    match refusal {
        Load::WrongHash => 1,
        Load::TrailingBytes => 2,
        Load::TooShort => 3,
        Load::Moved => 4,
        Load::Gzip(Gzip::Truncated) => 10,
        Load::Gzip(Gzip::BadHeader) => 11,
        Load::Gzip(Gzip::BadBlockType) => 12,
        Load::Gzip(Gzip::BadStoredLength) => 13,
        Load::Gzip(Gzip::BadCodeLengths) => 14,
        Load::Gzip(Gzip::BadSymbol) => 15,
        Load::Gzip(Gzip::DistanceTooFar) => 16,
        Load::Gzip(Gzip::OutputFull) => 17,
        Load::Gzip(Gzip::WrongChecksum) => 18,
        Load::Gzip(Gzip::WrongLength) => 19,
        Load::Image(Refusal::NotAnImage) => 30,
        Load::Image(Refusal::NoSize) => 31,
        Load::Image(Refusal::Misaligned) => 32,
        Load::Image(Refusal::TreeTooLong) => 33,
        Load::Image(Refusal::DoesNotFit) => 34,
    }
}

/// Loads each kernel, and looks at all the memory around what it may write.
#[expect(
    clippy::large_stack_arrays,
    reason = "the test program's stack has room for a guest's memory"
)]
fn loads() -> Result<usize, Failure> {
    /// The work area between guards.
    #[repr(C)]
    struct Guarded {
        before: [u8; GUARD],
        work: Work,
        after: [u8; GUARD],
    }
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholekernelload.vectors"));
    // Never cleared: what an earlier kernel left there must not matter.
    let mut guarded = Guarded {
        before: [0xa5; GUARD],
        work: Work::new(),
        after: [0xa5; GUARD],
    };
    let mut file = [0; 0x1100];
    let mut kernel = [0; 0x1100];
    let mut memory = [0; 0x5000 + 2 * GUARD];
    each(VECTORS, 229, |line| {
        let (base, size) = (Ipa::new(line.next()?), line.size()?);
        let hash = line.take()?;
        let file = line.memory(&mut file)?;
        let [initramfs, tree] = line.take()?;
        let start = GUARD.checked_add(line.size()?)?;
        for (at, byte) in memory.iter_mut().enumerate() {
            *byte = unwritten(at);
        }
        let ram = memory.get_mut(GUARD..)?.get_mut(..size)?;
        let beside = Beside { initramfs, tree };
        let answer = load(file, &hash, base, ram, beside, &mut guarded.work);
        let (before, rest) = memory.split_at_checked(start)?;
        let mut agrees = is_unwritten(before, 0)
            && guarded.before == [0xa5; GUARD]
            && guarded.after == [0xa5; GUARD];
        if line.next()? == 0 {
            let end = GUARD.checked_add(size)?;
            agrees &= is_unwritten(memory.get(end..)?, end);
            return Some(agrees && answer.map_err(code) == Err(line.next()?));
        }
        let addresses = line.take()?;
        let kernel = line.memory(&mut kernel)?;
        let Ok(loaded) = answer else {
            return Some(false);
        };
        let l = loaded.layout;
        let (ours, after) = rest.split_at_checked(kernel.len())?;
        agrees &= [l.kernel.raw(), l.initramfs.raw(), l.tree.raw()] == addresses
            && usize::try_from(loaded.length) == Ok(kernel.len())
            && ours == kernel
            && is_unwritten(after, start.checked_add(kernel.len())?);
        Some(agrees)
    })
}

/// Writes each guest's device tree.
fn trees() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholedevicetree.vectors"));
    let mut text = [0; 2048];
    each(VECTORS, 2261, |line| {
        let [processors, ram_size, start, end, console, disk, network, terminal, entropy, socket, window, hears, common, variables] =
            line.take()?;
        let command_line = text.get_mut(..line.size()?)?;
        for byte in command_line.iter_mut() {
            *byte = u8::try_from(line.next()?).ok()?;
        }
        let guest = Guest {
            processors,
            ram_size,
            initramfs: Ipa::new(start)..Ipa::new(end),
            command_line,
            console: console == 1,
            devices: Devices {
                disk: disk == 1,
                network: network == 1,
                terminal: terminal == 1,
                entropy: entropy == 1,
                socket: socket == 1,
                window,
                hears: hears == 1,
                common,
                variables: variables == 1,
            },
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
            && length(processors, command_line, guest.console, guest.devices) == Ok(tree.len());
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
    each(VECTORS, 19036, |line| {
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
        if kind == 8 {
            return Some(guest.receive(cpu).is_ok());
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

/// Follows a guest that takes from its allowance.
fn allowances() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholeallowance.vectors"));
    let mut allowance = None;
    each(VECTORS, 2411, |line| match line.next()? {
        0 => {
            let [cost, burst, valid] = line.take()?;
            allowance = Rate::new(cost, burst).map(Allowance::new);
            Some(allowance.is_some() == (valid == 1))
        }
        1 => {
            let allowance = allowance.as_mut()?;
            let [now, wanted, before, granted, after] = line.take()?;
            Some(
                allowance.delay(now) == before
                    && allowance.take(now, wanted) == granted
                    && allowance.delay(now) == after,
            )
        }
        _ => None,
    })
}

/// Has guests pet their watchdogs, or not.
fn watchdogs() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholewatchdog.vectors"));
    let mut watchdog = Watchdog::new();
    each(VECTORS, 4005, |line| match line.next()? {
        0 => {
            watchdog = Watchdog::new();
            Some(true)
        }
        1 => {
            let [now, kind, register, value, warns, hung, delay] = line.take()?;
            let right = match kind {
                1 => {
                    watchdog.write(register, Untrusted::new(value), now);
                    true
                }
                2 => watchdog.read(register, now) == value,
                _ => {
                    watchdog.pass(now);
                    true
                }
            };
            Some(
                right
                    && (watchdog.warns(), watchdog.hung()) == (warns == 1, hung == 1)
                    && watchdog.delay(now).unwrap_or(0) == delay,
            )
        }
        _ => None,
    })
}

/// Follows guests through their lives.
fn lives() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholelifecycle.vectors"));
    const EVENTS: [Happens; 10] = [
        Happens::Begun,
        Happens::Pause,
        Happens::Resume,
        Happens::Start,
        Happens::Stop,
        Happens::Due,
        Happens::Ended(End::Shutdown),
        Happens::Ended(End::Reset),
        Happens::Ended(End::Hung),
        Happens::Ended(End::Broken),
    ];
    const ACTIONS: [Action; 5] = [
        Action::None,
        Action::Hold,
        Action::Go,
        Action::Halt,
        Action::Start,
    ];
    let mut life = None;
    each(VECTORS, 3005, |line| match line.next()? {
        0 => {
            let [restarted, cost, burst] = line.take()?;
            life = Some(Lifecycle::new(restarted == 1, Rate::new(cost, burst)?));
            Some(true)
        }
        1 => {
            let life = life.as_mut()?;
            let now = line.next()?;
            let event = EVENTS.get(line.size()?)?;
            let action = ACTIONS.get(line.size()?)?;
            let [origin, starts, waits, delay] = line.take()?;
            Some(
                life.happens(now, *event) == *action
                    && (life.origin(), life.starts()) == (origin, starts)
                    && life.delay(now) == (waits == 1).then_some(delay),
            )
        }
        _ => None,
    })
}

/// Finds the sectors of whole disks, while their guest changes them and starts again.
fn disks() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholeextent.vectors"));
    let mut disk = Extents::<8>::new();
    let mut words = [0; 8];
    let mut changes = Changes::new(&mut words);
    each(VECTORS, 18_526, |line| match line.next()? {
        0 => {
            disk = Extents::new();
            changes.forget();
            while let Some(first) = line.next() {
                let [count, access, changes] = line.take()?;
                disk.add(Extent {
                    first,
                    count,
                    access,
                    changes,
                })?;
            }
            Some(true)
        }
        1 => Some(disk.capacity() == line.next()?),
        2 => {
            let [sector, there, place, writable, to] = line.take()?;
            Some(
                disk.locate(sector, &changes) == (there == 1).then_some(place)
                    && disk.locate_to_write(sector) == (writable == 1).then_some(to),
            )
        }
        3 => {
            changes.add(line.next()?);
            Some(changes.suffice(&disk))
        }
        4 => {
            changes.forget();
            Some(true)
        }
        _ => None,
    })
}

/// Judges packets, and makes the headers that somebody gets for them.
fn packets() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholesocket.vectors"));
    let bytes = |words: [u64; 6]| {
        let mut bytes = [0; HEADER];
        for (part, word) in bytes.chunks_mut(8).zip(words) {
            part.copy_from_slice(word.to_le_bytes().get(..part.len())?);
        }
        Some(bytes)
    };
    each(VECTORS, 5760, |line| {
        let [own, reach, readable, writable, piece] = line.take()?;
        let header = bytes(line.take()?)?;
        let [verdict] = line.take()?;
        let given = bytes(line.take()?)?;
        let header = Header::new(u32::try_from(own).ok()?, Untrusted::new(header));
        let (code, answer) = match header.judge(reach, readable, writable) {
            Verdict::Refuse => (0, [0; HEADER]),
            Verdict::Drop => (1, [0; HEADER]),
            Verdict::Reset => (2, header.reset()),
            Verdict::Pass(receiver) => (
                u64::try_from(receiver).ok()?.checked_add(3)?,
                header.passed(u32::try_from(piece).ok()?),
            ),
        };
        Some(code == verdict && answer == given)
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
    let mut map = MemoryMap::<1>::new();
    let mut device = Transport::<3>::exposed(Device {
        id: 0,
        vendor: 0,
        offered: 0,
        required: 0,
        limits: [0; 3],
    });
    each(VECTORS, 52656, |line| {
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
                let described = Device {
                    id,
                    vendor,
                    offered,
                    required,
                    limits,
                };
                device = if line.next()? == 1 {
                    let [base, size] = line.take()?;
                    Transport::confined(described, Ipa::new(base), size).ok()?
                } else {
                    Transport::exposed(described)
                };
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
                    4 => Effect::Release,
                    5 => Effect::Stop(line.size()?),
                    6 => Effect::Wait,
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
                3 => device.released(),
                4 => device.stopped(line.size()?),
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

/// The most descriptors a queue of the vectors has.
const LARGEST: usize = 128;

/// A guest's memory that answers each read with what the next one of a line did, and
/// notes whether every access is the one the line gives.
struct Script {
    published: u16,
    /// The place of the available ring that is read, and what it holds.
    head: (usize, u16),
    /// Each descriptor's entry, address and detail.
    descriptors: [(usize, [u64; 2]); LARGEST],
    count: usize,
    /// How many descriptors were read, and how many heads.
    read: (usize, usize),
    /// The element written and its place, and the index written after it.
    written: (Option<(usize, u64)>, Option<u16>),
    /// The driver's flags and `used_event`, and whether the second is read.
    wishes: ([u16; 2], bool),
    /// The index the device waits for.
    listened: Option<u16>,
    agrees: bool,
}

impl Script {
    const NOTHING: Self = Self {
        published: 0,
        head: (0, 0),
        descriptors: [(0, [0; 2]); LARGEST],
        count: 0,
        read: (0, 0),
        written: (None, None),
        wishes: ([0; 2], false),
        listened: None,
        agrees: true,
    };
}

impl Rings for Script {
    fn published(&mut self) -> Untrusted<u16> {
        Untrusted::new(self.published)
    }

    fn head(&mut self, place: usize) -> Untrusted<u16> {
        self.read.1 += 1;
        self.agrees &= self.head.0 == place;
        Untrusted::new(self.head.1)
    }

    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        let planned = self.descriptors.get(..self.count).unwrap_or_default();
        let next = planned.get(self.read.0).copied();
        self.read.0 += 1;
        let (expected, words) = next.unwrap_or((usize::MAX, [0; 2]));
        self.agrees &= expected == entry;
        words.map(Untrusted::new)
    }

    fn put(&mut self, place: usize, element: u64) {
        self.agrees &= self.written == (None, None);
        self.written.0 = Some((place, element));
    }

    fn publish(&mut self, index: u16) {
        self.agrees &= self.written.0.is_some();
        self.written.1 = Some(index);
    }

    fn wish(&mut self, named: bool) -> Untrusted<u16> {
        self.agrees &= self.wishes.1 == named;
        let [flags, event] = self.wishes.0;
        Untrusted::new(if named { event } else { flags })
    }

    fn listen(&mut self, index: u16) {
        self.listened = Some(index);
    }
}

/// Follows each device's use of a queue in hostile memory.
fn queues() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholevirtqueue.vectors"));
    let mut map = MemoryMap::<3>::new();
    let mut queue = Virtqueue::<LARGEST, 2>::new(1, 0).ok_or(Failure::Malformed(0))?;
    let mut chains = [const { Chain::new() }; 2];
    let mut rings = Script::NOTHING;
    each(VECTORS, 6113, |line| {
        let kind = line.next()?;
        if kind == 0 {
            queue = Virtqueue::new(line.short()?, line.next()?)?;
            chains = [const { Chain::new() }; 2];
            map = MemoryMap::new();
            for _ in 0..3 {
                let used_for = if line.next()? == 0 {
                    Use::Ram
                } else {
                    Use::Rom
                };
                let [base, size] = line.take()?;
                map.add(used_for, Ipa::new(base), size).ok()?;
            }
            return Some(true);
        }
        if kind == 3 {
            let named = line.next()? == 1;
            (rings.wishes, rings.agrees) = (([line.short()?, line.short()?], named), true);
            let told = queue.signal(&mut rings);
            return Some(rings.agrees && told == (line.next()? == 1));
        }
        if kind == 4 {
            (rings.published, rings.listened) = (line.short()?, None);
            let answer = queue.listen(&mut rings);
            let expected = if line.next()? == 0 {
                None
            } else {
                Some(line.short()?)
            };
            let waits = match line.next()? {
                0 => Ok(false),
                1 => Ok(true),
                _ => Err(odo_core_virtqueue::Refusal::Overrun),
            };
            return Some(rings.listened == expected && answer == waits);
        }
        let chain = chains.get_mut(line.size()?)?;
        (rings.read, rings.written, rings.agrees) = ((0, 0), (None, None), true);
        if kind == 2 {
            queue.give(&mut rings, chain, line.short()?);
            let expected = if line.next()? == 0 {
                (None, None)
            } else {
                (Some((line.size()?, line.next()?)), Some(line.short()?))
            };
            return Some(rings.agrees && rings.written == expected && !chain.is_held());
        }
        rings.published = line.short()?;
        let place = line.size()?;
        rings.head = (place, line.short()?);
        rings.count = line.size()?;
        for descriptor in rings.descriptors.get_mut(..rings.count)? {
            *descriptor = (line.size()?, line.take()?);
        }
        let answer = queue.take(&map, &mut rings, chain);
        let heads = usize::from(place < LARGEST);
        let mut agrees = rings.agrees && rings.read == (rings.count, heads);
        match line.next()? {
            0 => agrees &= answer == Ok(false) && !chain.is_held(),
            1 => {
                agrees &= answer == Ok(true) && chain.is_held();
                let mut elements = chain.elements();
                for _ in 0..line.next()? {
                    let expected: [u64; 4] = line.take()?;
                    agrees &= elements.next().is_some_and(|element| {
                        let buffer = &element.buffer;
                        let index = u64::try_from(buffer.index()).unwrap_or(u64::MAX);
                        let writable = element.writable.into();
                        [index, buffer.offset(), buffer.length(), writable] == expected
                    });
                }
                agrees &= elements.next().is_none();
            }
            2 => {
                let number = line.next()?;
                agrees &= answer.is_err_and(|refusal| refused(refusal) == number);
                agrees &= !chain.is_held();
            }
            _ => return None,
        }
        Some(agrees)
    })
}

/// The number of a refused chain's reason.
const fn refused(refusal: odo_core_virtqueue::Refusal) -> u64 {
    use odo_core_virtqueue::Refusal;
    match refusal {
        Refusal::EntryOutOfRange => 0,
        Refusal::Cycle => 1,
        Refusal::Indirect => 2,
        Refusal::Order => 3,
        Refusal::OutOfBounds => 4,
        Refusal::TooLong => 5,
        Refusal::Overrun => 6,
    }
}

/// A part of a line of the screen that one draws.
struct Part {
    first: u64,
    owner: Owner,
}

impl Part {
    /// The next one of a line, if there is one.
    fn next(line: &mut Numbers<'_>) -> Option<Self> {
        let first = line.next()?;
        let kind = line.next()?;
        let machine = line.machine()?;
        let [column, line] = line.take()?;
        let owner = match kind {
            0 => Owner::Ground,
            1 => Owner::Frame(machine),
            2 => Owner::Picture {
                machine,
                column,
                line,
            },
            _ => Owner::Bar,
        };
        Some(Self { first, owner })
    }

    /// Who draws column `x` of it.
    fn at(&self, x: u64) -> Owner {
        match self.owner {
            Owner::Picture {
                machine,
                column,
                line,
            } => Owner::Picture {
                machine,
                column: column.saturating_add(x.saturating_sub(self.first)),
                line,
            },
            other => other,
        }
    }
}

/// Follows the windows of each screen, and draws lines of it.
fn desks() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholewindows.vectors"));
    let mut desk: Option<Desk<4>> = None;
    let mut screen = 0;
    each(VECTORS, 1606, |line| {
        let step = line.next()?;
        if step == 0 {
            let [width, height, usable] = line.take()?;
            desk = Desk::new(width, height);
            screen = width;
            return Some(desk.is_some() == (usable == 1));
        }
        let desk = desk.as_mut()?;
        match step {
            1 => desk.open(line.machine()?, line.place()?).ok()?,
            2 => desk.close(line.machine()?),
            3 => desk.move_to(line.machine()?, line.place()?),
            4 => desk.raise(line.machine()?),
            5 => {
                let place = desk.place(line.machine()?);
                let expected = line.place()?;
                return Some(place == (expected.width != 0).then_some(expected));
            }
            6 => {
                let y = line.next()?;
                let mut part = Part::next(line)?;
                let mut after = Part::next(line);
                let mut x = 0;
                // Each answer has the owner that is due, and ends before the next.
                while let Some(stretch) = desk.at(x, y) {
                    while let Some(next) = after.take_if(|next| next.first <= x) {
                        part = next;
                        after = Part::next(line);
                    }
                    let end = after.as_ref().map_or(screen, |next| next.first);
                    if stretch.owner != part.at(x) || stretch.end <= x || stretch.end > end {
                        return Some(false);
                    }
                    x = stretch.end;
                }
                return Some(x == screen && after.is_none());
            }
            _ => return None,
        }
        Some(true)
    })
}

/// The sum of some bytes, as the vectors have it.
fn sum(bytes: &[u8]) -> u64 {
    let next = |sum: u32, byte: &u8| sum.wrapping_mul(31).wrapping_add(u32::from(*byte));
    u64::from(bytes.iter().fold(0, next))
}

/// Follows what guests ask of their screen devices, with the copies that the devices make.
fn displays() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholedisplay.vectors"));
    let mut map = MemoryMap::<1>::new();
    if map.add(Use::Ram, Ipa::new(0), 0x1_0000).is_err() {
        return Err(Failure::Malformed(0));
    }
    let mut device = None;
    let mut slots = [[0_u8; 576]; 3];
    let mut room = 0;
    let mut turn = 0;
    each(VECTORS, 3208, |line| {
        if line.next()? == 0 {
            room = line.size()?;
            let bytes = u64::try_from(room).ok()?;
            device = Some(Display::<3, 4>::new(bytes, line.short()?, line.short()?));
            slots = [[0; 576]; 3];
            turn = 0;
            return Some(true);
        }
        let device = device.as_mut()?;
        let queue = match line.next()? {
            0 => display::Queue::Control,
            _ => display::Queue::Cursor,
        };
        let length = line.size()?;
        let words: [u64; 7] = line.take()?;
        let mut bytes = [0; display::REQUEST];
        for (place, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *place = word.to_le_bytes();
        }
        let request = Request::new(Untrusted::new(bytes), length);
        let mut listed = [None; 5];
        for piece in listed.get_mut(..line.size()?)? {
            *piece = Some(line.take::<2>()?);
        }
        let pieces = listed.into_iter().flatten().map(|[address, length]| {
            let address = Untrusted::new(Ipa::new(address));
            map.buffer(address, Untrusted::new(length)).ok()
        });
        let mut whole = true;
        let answer = device.take(queue, &request, pieces, |run| {
            let first = run.piece.offset().saturating_add(run.from);
            let mut to = slots.get_mut(run.slot).map(|slot| slot.iter_mut());
            let to = to.iter_mut().flatten();
            let to = to.skip(usize::try_from(run.to).unwrap_or(usize::MAX));
            let mut copied = 0;
            for (byte, address) in to.zip(first..first.saturating_add(run.length)) {
                let value = address.wrapping_mul(7).wrapping_add(address >> 8);
                *byte = value.wrapping_add(turn).to_le_bytes()[0];
                copied += 1;
            }
            whole &= copied == run.length && run.from + run.length <= run.piece.length();
        });
        turn += 1;
        let place = |slot: usize| u64::try_from(slot).map_or(0, |slot| slot + 1);
        let shown = device.shown().map_or([0; 5], |shown| {
            let part = shown.part;
            [place(shown.slot), part.x, part.y, part.width, part.height]
        });
        let pointer = device.pointer();
        let image = pointer
            .image
            .map_or([0; 3], |image| [place(image.slot), image.x, image.y]);
        let sums = slots
            .each_ref()
            .map(|slot| sum(slot.get(..room).unwrap_or_default()));
        Some(
            whole
                && sum(answer.reply(request.fence()).bytes()) == line.next()?
                && shown == line.take()?
                && [pointer.x, pointer.y] == line.take()?
                && image == line.take()?
                && sums == line.take()?,
        )
    })
}

/// The next event of a line, if there is one.
fn event(line: &mut Numbers<'_>) -> Option<Event> {
    let [kind, a, b] = line.take()?;
    let place = u16::try_from(a).ok()?;
    Some(match kind {
        0 => Event::Report,
        1 => Event::Key {
            code: place,
            down: b == 1,
        },
        2 => Event::Across(place),
        3 => Event::Downwards(place),
        _ => Event::Wheel {
            sideways: a == 1,
            steps: u32::try_from(b).ok()?.cast_signed(),
        },
    })
}

/// The next listener of a line, if there is one.
fn listener(line: &mut Numbers<'_>) -> Option<Listener> {
    let number: u32 = line.short()?;
    Some(number.checked_sub(1).map(VmId::new))
}

/// The keys whose bits are set in the next five words of a line.
fn keys(line: &mut Numbers<'_>) -> Option<Keys> {
    let words: [u64; 5] = line.take()?;
    let mut keys = Keys::new();
    for code in 0..320_u16 {
        let word = words.get(usize::from(code / 64))?;
        if word >> (code % 64) & 1 == 1 {
            keys.hear(Event::Key { code, down: true });
        }
    }
    Some(keys)
}

/// Follows who hears a keyboard and a pointer, and what each of them is told.
fn seats() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholefocus.vectors"));
    let mut seat = Seat::new();
    each(VECTORS, 1884, |line| {
        let step = line.next()?;
        let mut right = true;
        match step {
            0 => {
                seat = Seat::new();
                return Some(true);
            }
            3 => {
                let (before, now) = (keys(line)?, keys(line)?);
                before.settle(&now, |said| right &= event(line) == Some(said));
                return Some(right && line.next().is_none());
            }
            _ => {}
        }
        let happens = if step == 1 { event(line) } else { None };
        let turned = if step == 2 { listener(line) } else { None };
        let (focus, told) = (listener(line)?, keys(line)?);
        let hear = |said: Said| {
            right &= listener(line) == Some(said.to) && event(line) == Some(said.event);
        };
        match (happens, turned) {
            (Some(event), _) => seat.take(event, hear),
            (_, Some(to)) => seat.turn_to(to, hear),
            _ => return None,
        }
        // Nobody but the listener believes that a key is held.
        let other = Some(VmId::new(9));
        Some(
            right
                && line.next().is_none()
                && seat.focus() == focus
                && seat.belief(focus) == told
                && seat.belief(other) == Keys::new(),
        )
    })
}

/// Follows what machines write and somebody types at one terminal, and what it is sent.
fn terminals() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholemultiplexer.vectors"));
    let mut screen = None;
    each(VECTORS, 6111, |line| {
        let step = line.next()?;
        if step == 0 {
            screen = Screen::new(line.short()?);
            return Some(screen.is_some());
        }
        let screen = screen.as_mut()?;
        let from = if step == 1 { listener(line)? } else { None };
        let byte = line.short()?;
        let to = if step == 2 { listener(line)? } else { None };
        let focus = listener(line)?;
        let mut right = true;
        let send = |bytes: &[u8]| {
            for &byte in bytes {
                right &= line.next() == Some(byte.into());
            }
        };
        let heard = if step == 1 {
            screen.write(from, byte, send);
            None
        } else {
            screen.take(byte, send)
        };
        Some(right && line.next().is_none() && heard == to && screen.focus() == focus)
    })
}

/// Follows what drivers ask a keyboard and a pointer of themselves.
fn input_devices() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholevirtioinput.vectors"));
    let mut device = None;
    each(VECTORS, 3940, |line| {
        let step = line.next()?;
        if step == 0 {
            let kind = match line.next()? {
                0 => input::Kind::Keyboard,
                _ => input::Kind::Pointer,
            };
            device = Some(input::Configuration::new(kind));
            return Some(true);
        }
        let device = device.as_mut()?;
        let (offset, width, value) = (line.next()?, line.width()?, line.next()?);
        if step == 1 {
            device.write(offset, width, Untrusted::new(value));
            return Some(true);
        }
        Some(device.read(offset, width) == value)
    })
}

/// Sends frames through switches, and says where they go.
fn switches() -> Result<usize, Failure> {
    const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholeswitch.vectors"));
    let address = |number: u64| {
        let bytes = number.to_le_bytes();
        core::array::from_fn(|n| bytes.get(n).copied().unwrap_or(0))
    };
    let mut switch = None;
    each(VECTORS, 10280, |line| {
        if line.next()? == 0 {
            let ports: [u64; 8] = line.take()?;
            let mut made = [Port {
                address: LinkAddress::new([0; 6]),
                flows: 0,
            }; 4];
            for (port, [number, flows]) in made.iter_mut().zip(ports.as_chunks().0) {
                *port = Port {
                    address: LinkAddress::new(address(*number)),
                    flows: *flows,
                };
            }
            switch = Some(Switch::new(made)?);
            return Some(true);
        }
        let from = line.size()?;
        let frame = line.take::<2>()?.map(address);
        let receivers = switch.as_ref()?.receivers(from, Untrusted::new(frame));
        Some(receivers.raw() == line.next()?)
    })
}
