// SPDX-License-Identifier: MIT
//! A record of what the first guest did and what became of it, for `tests/HostileJudge.lean`.
//!
//! It is written where the monitor and the devices reach what is the guest's: an exit and its answer, a
//! look into a queue, bytes that come from its memory or go there, a sector.  It says what
//! each of these gave, so nothing has to be known of when the guest changed its memory.  Nothing of Odo's
//! own code writes it.
//!
//! A record is 64-bit words, the lowest byte first.  The first word has its kind in bits 0 to 7, the device
//! in 8 to 15, the queue in 16 to 23, and from bit 32 on how many words follow.  Bytes come after the
//! words, with how many they are before them, and zeros up to a whole word.
//!
//! Whoever writes a record may have any other lock, and takes none after this one.

use core::ffi::CStr;
use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

use odo_monitor::{Machine, Virtio};

use crate::hardware::{number, stop, File, Lock};

/// What a record is about.
#[derive(Clone, Copy)]
#[repr(u8)]
pub(crate) enum Kind {
    /// The guest begins.
    Begun = 1,
    /// An exit: the processor, the syndrome, the address, the operand, the first four registers, the
    /// program counter, the status, the other address, and two registers of its kernel's.
    Exit = 2,
    /// The answer to the exit before: which, and its numbers.
    Reply = 3,
    /// The console printed a byte.
    Printed = 4,
    /// A processor begins.
    Arrived = 5,
    /// The driver started the device: the features, and for each queue its size and areas.
    Start = 10,
    Notify = 11,
    Release = 12,
    /// The driver is to be told.
    Answered = 13,
    /// The device says that its driver broke a rule.
    Broken = 14,
    /// The index that the driver published was read.
    Published = 20,
    /// A place of the available ring was read.
    Head = 21,
    /// A descriptor was read: its number and its two words.
    Descriptor = 22,
    /// A place of the used ring was written.
    Put = 23,
    /// The index of the used ring was.
    Publish = 24,
    /// What the driver asks for was read: whether by its index, and what it was.
    Wish = 25,
    /// The device wrote which index it waits for.
    Listen = 26,
    /// Bytes of the pool were read from an offset, or written there.
    Read = 30,
    Write = 31,
    /// A sector of the real disk was read or written.
    SectorRead = 32,
    SectorWrite = 33,
    /// A frame left the device.
    Frame = 34,
}

/// The guest whose doings are written down.
const TRACED: usize = 0;

/// Whether there is a record now, so that nobody else pays for it.
static ON: AtomicBool = AtomicBool::new(false);
static LOG: Lock<Option<Log>> = Lock::new(None);

/// What was not yet written to the file.
struct Log {
    file: File,
    /// How long the file is.
    written: u64,
    room: &'static mut [u8],
    waiting: usize,
}

impl Log {
    fn add(&mut self, bytes: &[u8]) {
        if self.waiting + bytes.len() > self.room.len() {
            self.write();
        }
        let place = self.room.get_mut(self.waiting..self.waiting + bytes.len());
        let Some(place) = place else {
            stop(format_args!("bench: too long a record"));
        };
        place.copy_from_slice(bytes);
        self.waiting += bytes.len();
    }

    fn write(&mut self) {
        let waiting = self.room.get(..self.waiting).unwrap_or_default();
        if !self.file.write(self.written, waiting) {
            stop(format_args!("bench: the record is not written"));
        }
        self.written += number(self.waiting);
        self.waiting = 0;
    }
}

/// Begins a record in this file of the host's, which is there and empty, with this room.
pub(crate) fn begin(name: &CStr, room: &'static mut [u8]) {
    let Some(file) = File::open(name) else {
        stop(format_args!("bench: no file {name:?} for the record"));
    };
    *LOG.take() = Some(Log {
        file,
        written: 0,
        room,
        waiting: 0,
    });
    ON.store(true, Relaxed);
}

/// Writes what there is to the file.
pub(crate) fn end() {
    if ON.swap(false, Relaxed) {
        if let Some(log) = LOG.take().as_mut() {
            log.write();
        }
    }
}

/// Whose device and which queue a record is about.
#[derive(Clone, Copy)]
pub(crate) struct Of {
    guest: usize,
    device: u8,
    queue: u8,
}

impl Of {
    /// A guest, and no device.
    pub(crate) const fn guest(guest: usize) -> Self {
        Self {
            guest,
            device: u8::MAX,
            queue: 0,
        }
    }

    pub(crate) fn device(guest: usize, device: Virtio) -> Self {
        Self {
            guest,
            device: u8::try_from(device.place()).unwrap_or(u8::MAX),
            queue: 0,
        }
    }

    pub(crate) fn queue(self, queue: usize) -> Self {
        Self {
            queue: u8::try_from(queue).unwrap_or(u8::MAX),
            ..self
        }
    }

    /// Writes a record.
    pub(crate) fn note(self, kind: Kind, words: &[u64]) {
        self.write(kind, words, None);
    }

    /// Writes one with bytes at its end.
    pub(crate) fn bytes(self, kind: Kind, words: &[u64], bytes: &[u8]) {
        self.write(kind, words, Some(bytes));
    }

    fn write(self, kind: Kind, words: &[u64], bytes: Option<&[u8]>) {
        if self.guest != TRACED || !ON.load(Relaxed) {
            return;
        }
        let mut taken = LOG.take();
        let Some(log) = taken.as_mut() else {
            return;
        };
        let more = bytes.map_or(0, |bytes| 1 + bytes.len().div_ceil(8));
        let first = u64::from(kind as u8)
            | u64::from(self.device) << 8
            | u64::from(self.queue) << 16
            | number(words.len() + more) << 32;
        log.add(&first.to_le_bytes());
        for word in words {
            log.add(&word.to_le_bytes());
        }
        if let Some(bytes) = bytes {
            log.add(&number(bytes.len()).to_le_bytes());
            log.add(bytes);
            let rest = bytes.len().next_multiple_of(8) - bytes.len();
            log.add([0; 8].get(..rest).unwrap_or_default());
        }
    }

    /// Tells the machine that the device gave buffers back.
    pub(crate) fn answered(self, machine: &mut Machine, device: Virtio) {
        self.note(Kind::Answered, &[]);
        machine.answered(device);
    }

    /// Tells it that the driver broke a rule.
    pub(crate) fn broken(self, machine: &mut Machine, device: Virtio) {
        self.note(Kind::Broken, &[]);
        machine.broken(device);
    }
}
