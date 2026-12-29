// SPDX-License-Identifier: MIT
//! Virtio sockets between guests: it takes the packets that each sends from one of its queues, and puts
//! them in the buffers of the guest that they are for.
//!
//! It decides nothing about what a guest chose.  The queue's core takes each chain of buffers, all of
//! which then lie in the memory that the device can reach, and `odo-core-socket` says what
//! becomes of a packet, who gets it, with which header, and how much of its data goes in a buffer.
//!
//! **It keeps no data.**  A packet goes from the sender's buffers to the receiver's, and the sender gets its
//! buffers back once all of it is there.  So nothing is lost, and a sender whose receiver has no
//! buffers waits, as the standard lets a device do.
//!
//! **It waits for nobody without end.**  A guest that has given no buffer for a certain time, while a packet
//! waited for one, is as one that is not there until it gives one: whoever sends to it is answered with a
//! reset, at once.  So a guest that is held, or hangs, or wants to, holds up what others send for that
//! time, once.
//!
//! **The memory is hostile.**  A header is copied once, before anyone looks at it.  Each byte of data is read
//! once.
//!
//! It allocates nothing, and one call moves a limited number of packets, in turns between the guests, so
//! one that sends without end does not keep the others from it.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{length, Bytes, Memory};
use odo_core_memory_map::MemoryMap;
use odo_core_socket::{piece, Header, Verdict, HEADER, MOST_MACHINES};
use odo_core_virtqueue::{Chain, Rings, Virtqueue};
use odo_types::Untrusted;

pub use odo_core_socket::address;

/// How many bytes are copied at once.
const PIECE: usize = 512;

/// The bytes in a header, as a count.
const HEADER_LENGTH: u32 = 44;

/// What a guest's driver gave the device: the memory that it shares, by a map with that alone, and its
/// two queues, if it enabled them.
#[derive(Debug)]
pub struct Driver<R, M> {
    /// Where the memory is for the guest.
    pub map: MemoryMap<1>,
    /// The memory.
    pub memory: M,
    /// How many entries each queue has, and its rings: buffers for what the guest receives, and
    /// then what it sends.
    pub queues: [Option<(u32, R)>; 2],
    /// The features that it agreed to.
    pub features: u64,
}

/// A queue at work.
#[derive(Debug)]
struct Queue<const N: usize, const W: usize, R> {
    entries: Virtqueue<N, W>,
    rings: R,
    chain: Chain<N>,
}

impl<const N: usize, const W: usize, R: Rings> Queue<N, W, R> {
    /// Takes the next chain.  Whether there was one: if not, the driver tells of the next.
    fn take(&mut self, map: &MemoryMap<1>) -> Result<bool, Broken> {
        loop {
            let taken = self.entries.take(map, &mut self.rings, &mut self.chain);
            if taken.map_err(|_| Broken)? {
                return Ok(true);
            }
            if !self.entries.listen(&mut self.rings).map_err(|_| Broken)? {
                return Ok(false);
            }
        }
    }

    /// Gives the chain back, with so many bytes written.
    fn give(&mut self, written: u32) {
        self.entries.give(&mut self.rings, &mut self.chain, written);
    }
}

/// A driver broke a rule.
#[derive(Clone, Copy, Debug)]
struct Broken;

/// A packet that is on its way.
#[derive(Clone, Copy, Debug)]
struct Sending {
    header: Header,
    /// How many bytes of it are there to read and to write.
    room: [u64; 2],
    /// How much of its data the receiver has.
    passed: u64,
}

/// A guest whose driver runs the device.
#[derive(Debug)]
struct Guest<const N: usize, const W: usize, R, M> {
    map: MemoryMap<1>,
    memory: M,
    incoming: Option<Queue<N, W, R>>,
    outgoing: Option<Queue<N, W, R>>,
    sending: Option<Sending>,
    /// Since when a packet waits for a buffer of this guest's.
    awaited: Option<u64>,
}

/// What a guest is to be told.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[must_use]
pub struct Told {
    /// Its driver must be interrupted.
    pub signal: bool,
    /// Its driver is broken, and the device does nothing more for it until it is started again.
    pub broken: bool,
}

/// What came of [`Relay::serve`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Served<const G: usize> {
    /// What each guest is to be told.
    pub told: [Told; G],
    /// Whether there may be more to do that nobody will tell of.
    pub more: bool,
    /// When to call again though nobody tells of anything: a packet has waited for long enough then.
    pub until: Option<u64>,
}

/// The socket devices of `G` guests, whose queues have at most `N` entries, for which a walk needs `W`
/// words.
#[derive(Debug)]
pub struct Relay<const G: usize, const N: usize, const W: usize, R, M> {
    /// Bit `j` says that the guest reaches guest `j`.
    reach: [u64; G],
    /// For how long a packet waits for a guest that takes none.
    patience: u64,
    guests: [Option<Guest<N, W, R, M>>; G],
}

/// How a step went.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// Something was done.
    Done,
    /// There is nothing to do, or no room for it, and a driver tells when there is.
    Waits,
    /// There is no room for it, and there need not be any from this time on.
    WaitsUntil(u64),
    /// This guest's driver broke a rule.
    Broken(usize),
}

impl<const G: usize, const N: usize, const W: usize, R: Rings, M: Memory> Relay<G, N, W, R, M> {
    /// The devices of guests of which each reaches those that a word of its own says: bit `j` is for guest `j`.
    /// A packet waits for `patience` for a guest that takes none, in the unit of the times that
    /// [`Relay::serve`] gets.
    #[must_use]
    pub const fn new(reach: [u64; G], patience: u64) -> Self {
        const { assert!(G <= MOST_MACHINES) }
        Self {
            reach,
            patience,
            guests: [const { None }; G],
        }
    }

    /// A guest's driver starts its device.  Whether it did: a queue may be too long, or there may be
    /// no such guest.
    pub fn start(&mut self, guest: usize, driver: Driver<R, M>) -> bool {
        let Some(place) = self.guests.get_mut(guest) else {
            return false;
        };
        let mut queues = [None, None];
        for (queue, given) in queues.iter_mut().zip(driver.queues) {
            if let Some((size, rings)) = given {
                let Some(entries) = Virtqueue::new(size, driver.features) else {
                    return false;
                };
                *queue = Some(Queue {
                    entries,
                    rings,
                    chain: Chain::new(),
                });
            }
        }
        let [incoming, outgoing] = queues;
        *place = Some(Guest {
            map: driver.map,
            memory: driver.memory,
            incoming,
            outgoing,
            sending: None,
            awaited: None,
        });
        true
    }

    /// Lets go of a guest's queues and memory.  What was on its way to it is answered with a reset.
    pub fn release(&mut self, guest: usize) {
        if let Some(guest) = self.guests.get_mut(guest) {
            *guest = None;
        }
    }

    /// Moves packets, at most `most` pieces of each guest's, when the time is `now`.
    pub fn serve(&mut self, most: usize, now: u64) -> Served<G> {
        let mut told = [Told::default(); G];
        let mut more = true;
        let mut until = None;
        for _ in 0..most {
            more = false;
            until = None;
            for guest in 0..G {
                match self.step(guest, now) {
                    Step::Done => more = true,
                    Step::Waits => {}
                    Step::WaitsUntil(end) => until = until.into_iter().chain([end]).min(),
                    Step::Broken(guest) => {
                        more = true;
                        self.release(guest);
                        if let Some(told) = told.get_mut(guest) {
                            told.broken = true;
                        }
                    }
                }
            }
            if !more {
                break;
            }
        }
        for (told, guest) in told.iter_mut().zip(&mut self.guests) {
            let Some(guest) = guest else {
                continue;
            };
            for queue in [&mut guest.incoming, &mut guest.outgoing]
                .into_iter()
                .flatten()
            {
                told.signal |= queue.entries.signal(&mut queue.rings);
            }
        }
        Served { told, more, until }
    }

    /// Moves a piece of a guest's next packet.
    fn step(&mut self, from: usize, now: u64) -> Step {
        // Whoever has no buffers for packets is not there.
        let there = (0_u32..)
            .zip(&self.guests)
            .filter(|(_, guest)| guest.as_ref().is_some_and(|guest| guest.incoming.is_some()))
            .fold(0, |there, (n, _)| there | 1_u64 << n);
        let reach = self.reach.get(from).copied().unwrap_or(0) & there;
        let Some(sender) = self.guests.get_mut(from).and_then(Option::as_mut) else {
            return Step::Waits;
        };
        let sending = match sender.next(from) {
            Ok(Some(sending)) => sending,
            Ok(None) => return Step::Waits,
            Err(Broken) => return Step::Broken(from),
        };
        let [readable, writable] = sending.room;
        let mut verdict = sending.header.judge(reach, readable, writable);
        if let Verdict::Pass(to) = verdict {
            match self.pass(from, to, sending, now) {
                Some(step) => return step,
                // It is as if it were not there.
                None => verdict = sending.header.judge(0, readable, writable),
            }
        }
        let Some(sender) = self.guests.get_mut(from).and_then(Option::as_mut) else {
            return Step::Waits;
        };
        match verdict {
            Verdict::Drop => sender.finish(),
            Verdict::Reset => sender.reset(&sending.header).unwrap_or(Step::Broken(from)),
            // Nobody is reached, so there is nobody to pass it to.
            Verdict::Refuse | Verdict::Pass(_) => Step::Broken(from),
        }
    }

    /// Moves a piece of a packet to another guest, or gives `None` if that has taken nothing for too long.
    fn pass(&mut self, from: usize, to: usize, sending: Sending, now: u64) -> Option<Step> {
        let Ok([Some(sender), Some(receiver)]) = self.guests.get_disjoint_mut([from, to]) else {
            return Some(Step::Broken(from));
        };
        let step = pass(sender, receiver, sending).unwrap_or(Step::Broken(to));
        if step != Step::Waits {
            receiver.awaited = None;
            return Some(step);
        }
        let since = *receiver.awaited.get_or_insert(now);
        let end = since.saturating_add(self.patience);
        (now < end).then_some(Step::WaitsUntil(end))
    }
}

impl<const N: usize, const W: usize, R: Rings, M: Memory> Guest<N, W, R, M> {
    /// The packet that is on its way, or the next that the guest sends.
    fn next(&mut self, own: usize) -> Result<Option<Sending>, Broken> {
        if self.sending.is_none() {
            let Some(queue) = &mut self.outgoing else {
                return Ok(None);
            };
            if !queue.take(&self.map)? {
                return Ok(None);
            }
            let mut header = [0; HEADER];
            Bytes::new(&queue.chain, false).read(&mut self.memory, &mut header);
            self.sending = Some(Sending {
                header: Header::new(
                    u32::try_from(own).unwrap_or(u32::MAX),
                    Untrusted::new(header),
                ),
                room: [false, true].map(|side| length(&queue.chain, side)),
                passed: 0,
            });
        }
        Ok(self.sending)
    }

    /// Gives the packet's buffers back.
    fn finish(&mut self) -> Step {
        self.sending = None;
        if let Some(queue) = &mut self.outgoing {
            queue.give(0);
        }
        Step::Done
    }

    /// Answers the guest's own packet with a reset.
    fn reset(&mut self, header: &Header) -> Result<Step, Broken> {
        let Some(queue) = &mut self.incoming else {
            return Ok(self.finish());
        };
        if !queue.take(&self.map)? {
            return Ok(Step::Waits);
        }
        room(&queue.chain, 0)?;
        Bytes::new(&queue.chain, true).write(&mut self.memory, &header.reset());
        queue.give(HEADER_LENGTH);
        Ok(self.finish())
    }
}

/// How many of the `left` bytes of data go in a chain that a driver gave to receive a packet.
fn room<const N: usize>(chain: &Chain<N>, left: u64) -> Result<u32, Broken> {
    if length(chain, false) != 0 {
        return Err(Broken);
    }
    let left = u32::try_from(left).unwrap_or(u32::MAX);
    piece(left, length(chain, true)).ok_or(Broken)
}

/// Moves a piece of a packet to its receiver.  An error is the receiver's.
fn pass<const N: usize, const W: usize, R: Rings, M: Memory>(
    sender: &mut Guest<N, W, R, M>,
    receiver: &mut Guest<N, W, R, M>,
    sending: Sending,
) -> Result<Step, Broken> {
    let (Some(out), Some(queue)) = (&sender.outgoing, &mut receiver.incoming) else {
        return Ok(Step::Waits);
    };
    if !queue.take(&receiver.map)? {
        return Ok(Step::Waits);
    }
    let whole = sending.header.length();
    let count = room(&queue.chain, whole.saturating_sub(sending.passed))?;
    let after = sending.passed.saturating_add(HEADER_LENGTH.into());
    Bytes::new(&queue.chain, true).write(&mut receiver.memory, &sending.header.passed(count));
    copy(
        (&out.chain, &mut sender.memory, after),
        (&queue.chain, &mut receiver.memory),
        count,
    );
    queue.give(HEADER_LENGTH.saturating_add(count));
    let passed = sending.passed.saturating_add(count.into());
    if passed >= whole {
        return Ok(sender.finish());
    }
    sender.sending = Some(Sending { passed, ..sending });
    Ok(Step::Done)
}

/// Copies `count` bytes from a place in one chain to what follows the header in another.
fn copy<const N: usize, M: Memory>(
    (chain, memory, after): (&Chain<N>, &mut M, u64),
    (to_chain, to_memory): (&Chain<N>, &mut M),
    count: u32,
) {
    let mut from = Bytes::new(chain, false);
    from.skip(after);
    let mut to = Bytes::new(to_chain, true);
    to.skip(HEADER_LENGTH.into());
    let mut left = usize::try_from(count).unwrap_or(0);
    let mut bytes = [0; PIECE];
    while let Some(part) = bytes.get_mut(..left.min(PIECE)).filter(|p| !p.is_empty()) {
        from.read(memory, part);
        to.write(to_memory, part);
        left = left.saturating_sub(PIECE);
    }
}
