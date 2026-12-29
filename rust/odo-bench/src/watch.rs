// SPDX-License-Identifier: MIT
//! The guest beside the one that attacks.
//!
//! It works like any honest guest, over and over: it writes to its disks and reads them again, reads the
//! part of the disk that both guests start from, looks at its memory, and takes the frames and the
//! packets that come.  What it finds changed, or comes from anyone but the guest beside it, or takes too long, is a
//! failure, and then it switches itself off.  Its watchdog is on, so the bench sees it if this guest gets no
//! time to run.  It never ends by itself.

#![allow(unsafe_code)]

use core::fmt::Write;

use crate::driver::{
    areas, offered, peek, peek_half, poke, poke_half, starting, Device, ACKNOWLEDGE, DEVICES, DISK,
    NETWORK, NOTIFY, PENDING, SOCKET, STATUS, VARIABLES,
};
use crate::kernel::{load, store, Out, PET, WATCHDOG, WATCHDOG_TIME};

/// How many sectors the first part of its disk has, and where what both guests have begins on the real
/// one, as `guests/hostile.toml` says.
const OWN: u64 = 4096;
const SHARED: u64 = 16384;
/// How many sectors of the shared part, and of each disk, it uses.
const LOOKED_AT: u64 = 2048;
const USED: u64 = 64;

/// The memory that it looks at: nothing else is there.
const FREE: core::ops::Range<u64> = 0x4800_0000..0x4810_0000;

/// The entries in each of its queues.
const SIZE: u16 = 8;
/// Where a queue's buffers begin in the pool, and how far apart they are.
const BUFFERS: u64 = 0x1_0000;
const APART: u64 = 0x1000;
/// The bytes in each that it receives.
const ROOM: u64 = 0x800;

/// The addresses of both guests on the network, the first byte lowest.
const ATTACKER: u64 = 0x0100_006f_6402;
const WATCHER: u64 = 0x0200_006f_6402;

/// Something was wrong.
struct Harmed;

/// Says so.
fn harmed(what: core::fmt::Arguments<'_>) -> Harmed {
    let _ = writeln!(Out, "watcher: FAILED: {what}");
    Harmed
}

/// A queue that this guest uses.
struct Line {
    device: &'static Device,
    queue: u32,
    published: u16,
    seen: u16,
}

impl Line {
    fn area(&self, which: usize) -> u64 {
        let areas = areas(self.device.pool, self.queue.into());
        areas.get(which).copied().unwrap_or(0)
    }

    /// The device may have the chain that begins at this entry.
    fn publish(&mut self, head: u16) {
        let ring = self.area(1);
        poke_half(ring + 4 + 2 * u64::from(self.published % SIZE), head);
        self.published = self.published.wrapping_add(1);
        poke_half(ring + 2, self.published);
        store(self.device.registers + NOTIFY, self.queue);
    }

    /// The next chain that came back, and how many bytes are in it.
    fn used(&mut self) -> Option<(u16, u64)> {
        let ring = self.area(2);
        if peek_half(ring + 2) == self.seen {
            return None;
        }
        let element = peek((ring + 8 * u64::from(self.seen % SIZE) + 4) & !7);
        let after = peek(ring + 8 * u64::from(self.seen % SIZE) + 8);
        // An element begins in the middle of a word.
        let element = element >> 32 | after << 32;
        self.seen = self.seen.wrapping_add(1);
        let head = u16::try_from(element & 0xffff_ffff).unwrap_or(u16::MAX);
        Some((head, element >> 32))
    }

    /// Writes a descriptor.
    fn describe(&self, entry: u64, address: u64, length: u64, flags: u64) {
        let place = self.area(0) + 16 * entry;
        poke(place, address);
        poke(place + 8, length | flags << 32 | (entry + 1) << 48);
    }

    /// The next queue of the same device.
    const fn next(&self) -> Self {
        Self {
            device: self.device,
            queue: self.queue + 1,
            published: 0,
            seen: 0,
        }
    }

    /// Sends these words, in one buffer behind those of the queue before, if the last ones left.
    fn send(&mut self, words: &[u64], length: u64) {
        while self.used().is_some() {}
        if self.seen != self.published {
            return;
        }
        let at = self.buffer(SIZE);
        for (n, word) in (0..).zip(words) {
            poke(at + 8 * n, *word);
        }
        self.describe(0, at, length, 0);
        self.publish(0);
    }

    /// Gives the device buffers to write in, one for each entry.
    fn receive(&mut self) {
        for entry in 0..SIZE {
            let at = self.buffer(entry);
            self.describe(entry.into(), at, ROOM, 2);
            self.publish(entry);
        }
    }

    fn buffer(&self, entry: u16) -> u64 {
        self.device.pool + BUFFERS + APART * u64::from(entry)
    }

    /// Does one request for a sector of a disk, and says for how many ticks it took.
    fn transfer(&mut self, sector: u64, write: bool) -> Result<u64, Harmed> {
        let begin = read!("cntvct_el0");
        let base = self.buffer(0);
        poke(base, write.into());
        poke(base + 8, sector);
        poke(base + 16, 0xff);
        self.describe(0, base, 16, 1);
        self.describe(1, base + APART, 512, if write { 1 } else { 3 });
        self.describe(2, base + 16, 1, 2);
        self.publish(0);
        let limit = 2 * read!("cntfrq_el0");
        let (head, written) = loop {
            if let Some(used) = self.used() {
                break used;
            }
            if read!("cntvct_el0") - begin > limit {
                return Err(harmed(format_args!("sector {sector} takes too long")));
            }
        };
        let status = peek(base + 16) & 0xff;
        let expected = if write { 1 } else { 513 };
        if (head, written, status) != (0, expected, 0) {
            return Err(harmed(format_args!(
                "sector {sector}: chain {head}, {written} bytes, status {status}"
            )));
        }
        Ok(read!("cntvct_el0") - begin)
    }
}

/// A disk, and how often this guest wrote each sector that it uses.
struct Disk {
    line: Line,
    written: [u64; 64],
    longest: u64,
}

impl Disk {
    fn new(device: usize) -> Result<Self, Harmed> {
        let mut disk = Self {
            line: started(device, 0)?,
            written: [0; 64],
            longest: 0,
        };
        for sector in 0..USED {
            disk.write(sector)?;
        }
        Ok(disk)
    }

    /// Word `n` of a sector after it was written so often.
    fn word(sector: u64, times: u64, n: u64) -> u64 {
        (sector << 40 | times << 8 | n).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    fn written(&mut self, sector: u64) -> Option<&mut u64> {
        let place = usize::try_from(sector).ok()?;
        self.written.get_mut(place)
    }

    fn write(&mut self, sector: u64) -> Result<(), Harmed> {
        let times = self.written(sector).map_or(0, |times| {
            *times += 1;
            *times
        });
        let data = self.line.buffer(1);
        for n in 0..64 {
            poke(data + 8 * n, Self::word(sector, times, n));
        }
        let took = self.line.transfer(sector, true)?;
        self.longest = self.longest.max(took);
        Ok(())
    }

    fn read(&mut self, sector: u64, expected: impl Fn(u64) -> u64) -> Result<(), Harmed> {
        let took = self.line.transfer(sector, false)?;
        self.longest = self.longest.max(took);
        let data = self.line.buffer(1);
        match (0..64).find(|n| peek(data + 8 * n) != expected(*n)) {
            None => Ok(()),
            Some(n) => Err(harmed(format_args!(
                "word {n} of sector {sector} is another"
            ))),
        }
    }

    /// Reads one sector that this guest wrote, and writes it again.
    fn round(&mut self, round: u64) -> Result<(), Harmed> {
        let sector = round * 37 % USED;
        let times = self.written(sector).map_or(0, |times| *times);
        self.read(sector, |n| Self::word(sector, times, n))?;
        self.write(sector)
    }
}

/// Starts a device, and gives one of its queues.
fn started(number: usize, queue: u32) -> Result<Line, Harmed> {
    let Some(device) = DEVICES.get(number) else {
        return Err(harmed(format_args!("no device {number}")));
    };
    // It looks at the used ring all the time, so it asks for no interrupt.
    let features = offered(device) & !(1 << 29);
    for word in 0..u64::from(device.queues) * 0x4000 / 8 {
        poke(device.pool + 8 * word, 0);
    }
    starting(device, SIZE.into(), features, |register, value| {
        store(device.registers + register, value);
    });
    let status = load(device.registers + STATUS);
    if status != 15 {
        return Err(harmed(format_args!("device {number} has status {status}")));
    }
    Ok(Line {
        device,
        queue,
        published: 0,
        seen: 0,
    })
}

/// Takes what came, checks each, and gives the buffers back.  How much came.
fn taken(line: &mut Line, check: impl Fn(u64, u64) -> bool) -> Result<u64, Harmed> {
    let mut count = 0;
    while let Some((head, length)) = line.used() {
        if head >= SIZE || length > ROOM || !check(line.buffer(head), length) {
            return Err(harmed(format_args!(
                "{length} bytes in buffer {head} of {:#x} are not for this guest",
                line.device.registers
            )));
        }
        line.publish(head);
        count += 1;
    }
    let pending = load(line.device.registers + PENDING);
    if pending & 2 != 0 {
        return Err(harmed(format_args!(
            "the device at {:#x} says that this driver is broken",
            line.device.registers
        )));
    }
    store(line.device.registers + ACKNOWLEDGE, pending);
    Ok(count)
}

/// Whether a frame is from the guest beside this one, for this one or for a group.
fn is_frame(at: u64, length: u64) -> bool {
    let to = peek(at + 8) >> 32 | (peek(at + 16) & 0xffff) << 32;
    let from = peek(at + 16) >> 16;
    length >= 12 + 14 && from == ATTACKER && (to == WATCHER || to & 1 == 1)
}

/// Whether a packet is one of a stream from the guest beside this one.
fn is_packet(at: u64, length: u64) -> bool {
    let [source, destination, _, kind] = [0, 8, 16, 24].map(|offset| peek(at + offset));
    let (data, stream, operation) = (kind & 0xffff_ffff, kind >> 32 & 0xffff, kind >> 48);
    source == 3
        && destination == 4
        && stream == 1
        && (1..=7).contains(&operation)
        && length == 44 + data
}

/// Works until something is wrong.
pub(crate) fn run() {
    let second = read!("cntfrq_el0");
    for word in FREE.step_by(8) {
        poke(word, !word);
    }
    store(WATCHDOG_TIME, u32::try_from(2 * second).unwrap_or(0));
    store(WATCHDOG, 1);
    let Err(Harmed) = work(second) else {
        return;
    };
}

fn work(second: u64) -> Result<(), Harmed> {
    let mut disk = Disk::new(DISK)?;
    let mut variables = Disk::new(VARIABLES)?;
    let mut frames = started(NETWORK, 0)?;
    frames.receive();
    let mut packets = started(SOCKET, 0)?;
    packets.receive();
    let [mut frames_out, mut packets_out] = [frames.next(), packets.next()];
    let _ = writeln!(Out, "watcher: at work");
    let (mut arrived, mut next) = ([0; 2], read!("cntvct_el0") + second);
    for round in 0.. {
        store(PET, 0);
        disk.round(round)?;
        variables.round(round)?;
        let shared = round * 61 % LOOKED_AT;
        disk.read(OWN + shared, |n| {
            ((SHARED + shared) * 64 + n).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        })?;
        let page = FREE.start + round % 256 * 0x1000;
        if let Some(word) = (page..page + 0x1000)
            .step_by(8)
            .find(|word| peek(*word) != !*word)
        {
            return Err(harmed(format_args!("memory changed at {word:#x}")));
        }
        // Something for the other guest to take, or not: a frame for everybody, and data of a stream.
        frames_out.send(&[0, 0xffff_ffff << 32, WATCHER << 16 | 0xffff, 0], 12 + 60);
        packets_out.send(
            &[
                4,
                3,
                1 << 32 | 1,
                5 << 48 | 1 << 32 | 0x258,
                0x1_0000 << 32,
                0,
            ],
            44 + 600,
        );
        arrived[0] += taken(&mut frames, is_frame)?;
        arrived[1] += taken(&mut packets, is_packet)?;
        if read!("cntvct_el0") >= next {
            next += second;
            let [frames, packets] = arrived;
            let longest = disk.longest.max(variables.longest) * 1000 / second;
            let _ = writeln!(
                Out,
                "watcher: {} rounds, {frames} frames, {packets} packets, at most {longest} ms for the disk",
                round + 1
            );
        }
    }
    Ok(())
}
