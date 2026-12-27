// SPDX-License-Identifier: MIT
//! A virtio screen's backend: it takes a guest's requests from the device's two queues, does
//! them on the guest's own [`Display`] and gives them back.
//!
//! It decides nothing about what the guest chose.  The queue's core takes each chain of
//! buffers, the map's core resolves each piece of memory that a picture is in, and
//! `odo-core-display` says what a request does and which bytes a copy moves.  What is left is
//! to carry bytes between them.
//!
//! **The memory is hostile.**  Each byte of a request is read once, and so is each byte of a
//! copy.  A guest that draws while its picture is copied gets some of either.
//!
//! It allocates nothing, and one call does a limited number of requests, so a guest that asks
//! without end does not keep the monitor from anything else.  A request copies at most one slot.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{length, Bytes, Memory, Served};
use odo_core_display::{Display, Queue, Request, LIST, REQUEST};
use odo_core_memory_map::{Buffer, MemoryMap};
use odo_core_virtqueue::{Chain, Element, Refusal, Rings, Virtqueue};
use odo_types::{Ipa, Untrusted};

pub use odo_core_display::Run;

/// The bytes that describe a piece of memory in a request to attach it.
const PIECE: usize = 16;

/// Where the guest's pictures are kept.
pub trait Pictures {
    /// Copies bytes from the guest's memory into a slot, reading each once.  They lie in the
    /// piece and in the slot.
    fn copy(&mut self, run: Run<'_>);
}

/// The sizes of a control and a cursor queue, or `None` for one that the driver did not enable.
pub type Sizes = [Option<u32>; 2];

/// One guest's screen, while its driver runs it: `S` slots for pictures, each in at most `P`
/// pieces of memory, and queues of at most `N` entries, for which a walk needs `W` words.
#[derive(Debug)]
pub struct Screen<const S: usize, const P: usize, const N: usize, const W: usize> {
    display: Display<S, P>,
    /// The control queue, and then the cursor's.
    queues: [Option<Virtqueue<N, W>>; 2],
    chain: Chain<N>,
}

impl<const S: usize, const P: usize, const N: usize, const W: usize> Screen<S, P, N, W> {
    /// A screen with nothing on it, whose driver agreed to `features` and enabled queues of
    /// these sizes, or `None` if one is too long.
    #[must_use]
    pub fn start(display: Display<S, P>, sizes: Sizes, features: u64) -> Option<Self> {
        let mut queues = [const { None }; 2];
        for (queue, size) in queues.iter_mut().zip(sizes) {
            if let Some(size) = size {
                *queue = Some(Virtqueue::new(size, features)?);
            }
        }
        Some(Self {
            display,
            queues,
            chain: Chain::new(),
        })
    }

    /// What is on it, and what is kept for it.
    #[must_use]
    pub const fn display(&self) -> &Display<S, P> {
        &self.display
    }

    /// Does the requests that wait in one queue, up to `most` of them.  The memory that a
    /// picture is attached to must lie in RAM of this `map`.
    ///
    /// # Errors
    ///
    /// Why a chain was refused.  The driver is broken, and the screen does nothing more until
    /// it is started again.
    pub fn serve<const R: usize>(
        &mut self,
        from: Queue,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        pictures: &mut impl Pictures,
        most: usize,
    ) -> Result<Served, Refusal> {
        let [control, cursor] = &mut self.queues;
        let queue = match from {
            Queue::Control => control,
            Queue::Cursor => cursor,
        };
        let Some(queue) = queue else {
            return Ok(Served {
                signal: false,
                more: false,
            });
        };
        let mut more = true;
        for _ in 0..most {
            if queue.take(map, rings, &mut self.chain)? {
                let written = answer(&mut self.display, from, &self.chain, map, memory, pictures);
                queue.give(rings, &mut self.chain, written);
            } else {
                more = queue.listen(rings)?;
                if !more {
                    break;
                }
            }
        }
        Ok(Served {
            signal: queue.signal(rings),
            more,
        })
    }
}

/// Does one request, and gives how many bytes of the answer were written: as many as the
/// driver left room for.  Linux leaves none for the pointer's.
fn answer<const S: usize, const P: usize, const N: usize, const R: usize>(
    display: &mut Display<S, P>,
    from: Queue,
    chain: &Chain<N>,
    map: &MemoryMap<R>,
    memory: &mut impl Memory,
    pictures: &mut impl Pictures,
) -> u32 {
    let mut bytes = Bytes::new(chain, false);
    let mut start = [0; REQUEST];
    bytes.read(memory, &mut start);
    let request = usize::try_from(length(chain, false)).unwrap_or(usize::MAX);
    let request = Request::new(Untrusted::new(start), request);
    let mut list = List {
        kept: start.get(LIST..).unwrap_or_default(),
        rest: bytes,
        left: length(chain, false).saturating_sub(u64::try_from(LIST).unwrap_or(u64::MAX)),
    };
    let pieces = core::iter::from_fn(|| Some(list.next(map, memory)));
    let done = display.take(from, &request, pieces, |run| pictures.copy(run));
    let reply = done.reply(request.fence());
    let mut to = Bytes::new(chain, true);
    to.write(memory, reply.bytes());
    u32::try_from(to.passed()).unwrap_or(0)
}

/// The list of pieces in a request to attach memory.
struct List<'a, I> {
    /// The bytes of it that were read with the start of the request.  They are not read again.
    kept: &'a [u8],
    rest: Bytes<'a, I>,
    /// How many bytes of the request are left.
    left: u64,
}

impl<'a, I: Iterator<Item = &'a Element>> List<'a, I> {
    /// The next piece, or `None` if the request ends before it does or it is not in RAM.
    fn next<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        memory: &mut impl Memory,
    ) -> Option<Buffer> {
        self.left = self.left.checked_sub(16)?;
        let mut piece = [0; PIECE];
        let (kept, later) = self
            .kept
            .split_at_checked(PIECE)
            .unwrap_or((self.kept, &[]));
        self.kept = later;
        let (start, end) = piece.split_at_mut_checked(kept.len())?;
        start.copy_from_slice(kept);
        self.rest.read(memory, end);
        let ([address, length], _) = piece.as_chunks::<8>() else {
            return None;
        };
        let address = Untrusted::new(Ipa::new(u64::from_le_bytes(*address)));
        // The length has 32 bits, and what is after it means nothing.
        let [a, b, c, d, ..] = *length;
        let length = Untrusted::new(u32::from_le_bytes([a, b, c, d]).into());
        map.buffer(address, length).ok()
    }
}
