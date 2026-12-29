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
pub(crate) struct Kind(u8);

impl Kind {
    /// The guest begins, and counts from this count of the system, which has so many ticks a second.
    pub(crate) const BEGUN: Self = Self(1);
    /// An exit: the processor, the syndrome, the address, the operand, the first four registers, the
    /// program counter, the status, the other address, and two registers of its kernel's.
    pub(crate) const EXIT: Self = Self(2);
    /// The answer to the exit before: which, and its numbers.
    pub(crate) const REPLY: Self = Self(3);
    /// The console printed a byte.
    pub(crate) const PRINTED: Self = Self(4);
    /// A processor begins.
    pub(crate) const ARRIVED: Self = Self(5);
    /// The guest goes on after it was held, and counts from here now.
    pub(crate) const RESUMED: Self = Self(6);
    /// A processor has its turn: which, the system's count, and whether its virtual timer's line is up.
    pub(crate) const SETTLE: Self = Self(7);
    /// What the monitor says after that: whether the guest ends, or whether the turn is to end by itself,
    /// and in how many ticks.
    pub(crate) const TURN: Self = Self(8);
    /// Whether another processor is to have its turn: which, and what the monitor says.
    pub(crate) const DUE: Self = Self(9);
    /// The driver started the device: the features, and for each queue its size and areas.
    pub(crate) const START: Self = Self(10);
    pub(crate) const NOTIFY: Self = Self(11);
    pub(crate) const RELEASE: Self = Self(12);
    /// The driver is to be told.
    pub(crate) const ANSWERED: Self = Self(13);
    /// The device says that its driver broke a rule.
    pub(crate) const BROKEN: Self = Self(14);
    /// What the monitor was told when it asked for the system's count, or for the time.
    pub(crate) const COUNT: Self = Self(15);
    pub(crate) const TIME: Self = Self(16);
    /// The same for an identification register: its `CRm`, its `op2` and what the hardware has there.
    pub(crate) const IDENTIFICATION: Self = Self(17);
    /// How far the guest is with an interrupt that it was offered: 0 if it did not acknowledge it, 1 if it
    /// did, 2 if it is done with it.
    pub(crate) const PROGRESS: Self = Self(18);
    /// The monitor offers an interrupt: its number, who sent it, and its priority.
    pub(crate) const OFFER: Self = Self(19);
    /// The index that the driver published was read.
    pub(crate) const PUBLISHED: Self = Self(20);
    /// A place of the available ring was read.
    pub(crate) const HEAD: Self = Self(21);
    /// A descriptor was read: its number and its two words.
    pub(crate) const DESCRIPTOR: Self = Self(22);
    /// A place of the used ring was written.
    pub(crate) const PUT: Self = Self(23);
    /// The index of the used ring was.
    pub(crate) const PUBLISH: Self = Self(24);
    /// What the driver asks for was read: whether by its index, and what it was.
    pub(crate) const WISH: Self = Self(25);
    /// The device wrote which index it waits for.
    pub(crate) const LISTEN: Self = Self(26);
    /// The monitor takes back an interrupt that it offered.
    pub(crate) const TAKE_BACK: Self = Self(27);
    /// The keyboard or the pointer looks for something to tell.
    pub(crate) const LOOKS: Self = Self(28);
    /// Bytes of a picture were copied: to which slot, from where in the pool, to where, and how many.
    pub(crate) const COPY: Self = Self(29);
    /// Bytes of the pool were read from an offset, or written there.
    pub(crate) const READ: Self = Self(30);
    pub(crate) const WRITE: Self = Self(31);
    /// A sector of the real disk was read or written.
    pub(crate) const SECTOR_READ: Self = Self(32);
    pub(crate) const SECTOR_WRITE: Self = Self(33);
    /// A frame left the device.
    pub(crate) const FRAME: Self = Self(34);
    /// Bytes that the guest wrote left the device.
    pub(crate) const SAID: Self = Self(35);
    /// Bytes came that the guest is to have.
    pub(crate) const TOLD: Self = Self(36);
    /// What is on the guest's screen: nothing, or the slot, the pixels of a line, and the part.
    pub(crate) const SHOWN: Self = Self(37);
}

/// The guest whose doings are written down.
const TRACED: usize = 0;

/// The guest beside it.  Of that one only its sockets are written down, since they are the other end of the
/// first one's, and as those of a device that the first does not have.
const BESIDE: usize = 1;
const SOCKETS_BESIDE: u8 = 9;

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

/// Whether there is a record of this guest.
pub(crate) fn is_of(guest: usize) -> bool {
    guest == TRACED && ON.load(Relaxed)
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

    /// Who that is in the record, if it is there at all.
    fn named(self, kind: Kind) -> Option<u8> {
        let sockets = usize::from(self.device) == Virtio::Socket.place();
        let moves = [Kind::READ, Kind::WRITE, Kind::PUT, Kind::RELEASE].map(|kind| kind.0);
        match self.guest {
            TRACED => Some(self.device),
            BESIDE if sockets && moves.contains(&kind.0) => Some(SOCKETS_BESIDE),
            _ => None,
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
        if !ON.load(Relaxed) {
            return;
        }
        let Some(device) = self.named(kind) else {
            return;
        };
        let mut taken = LOG.take();
        let Some(log) = taken.as_mut() else {
            return;
        };
        let more = bytes.map_or(0, |bytes| 1 + bytes.len().div_ceil(8));
        let first = u64::from(kind.0)
            | u64::from(device) << 8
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
        self.note(Kind::ANSWERED, &[]);
        machine.answered(device);
    }

    /// Tells it that the driver broke a rule.
    pub(crate) fn broken(self, machine: &mut Machine, device: Virtio) {
        self.note(Kind::BROKEN, &[]);
        machine.broken(device);
    }
}
