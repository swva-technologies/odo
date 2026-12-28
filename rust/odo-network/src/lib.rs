// SPDX-License-Identifier: MIT
//! A virtio network device's backend: it takes the frames that a guest sends from one queue, and
//! puts those that come for it in the buffers of the other.
//!
//! It decides nothing about what the guest chose.  The queue's core takes each chain of buffers,
//! all of which then lie in the memory that the device can reach, and `odo-core-virtio-device`
//! says whether there is a frame in it, how long that is, and whether one fits.  Where a frame
//! goes is the switch's to say.
//!
//! **The memory is hostile.**  A frame is copied out of it once, before anyone looks at it, so what
//! the switch decides about is what the receivers get.
//!
//! It allocates nothing, and one call moves a limited number of frames, so a guest that sends
//! without end does not keep the device from its other guests.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{length, Bytes, Memory, Served};
use odo_core_memory_map::MemoryMap;
use odo_core_virtio_device::{frame_fits, sent, Sent, NETWORK_HEADER, RECEIVED};
use odo_core_virtqueue::{Chain, Refusal, Rings, Virtqueue};
use odo_types::Untrusted;

pub use odo_core_virtio_device::LONGEST_FRAME;

/// The frames that wait for the guest, in the order they came.
pub trait Frames {
    /// The first of them.
    fn first(&self) -> Option<&[u8]>;

    /// Forgets the first.
    fn pass(&mut self);
}

/// The two queues of a device whose driver runs it: at most `N` entries in each, for which a walk
/// needs `W` words.
#[derive(Debug)]
pub struct Network<const N: usize, const W: usize> {
    /// Buffers for frames that the guest receives, and then frames that it sends.
    queues: [Option<Virtqueue<N, W>>; 2],
    chain: Chain<N>,
    /// The device's own copy of a frame.
    frame: [u8; LONGEST_FRAME],
}

impl<const N: usize, const W: usize> Network<N, W> {
    /// The queues of a driver that agreed to `features` and enabled queues of these sizes, or
    /// `None` if one is too long.
    #[must_use]
    pub fn start(sizes: [Option<u32>; 2], features: u64) -> Option<Self> {
        let mut queues = [const { None }; 2];
        for (queue, size) in queues.iter_mut().zip(sizes) {
            if let Some(size) = size {
                *queue = Some(Virtqueue::new(size, features)?);
            }
        }
        Some(Self {
            queues,
            chain: Chain::new(),
            frame: [0; LONGEST_FRAME],
        })
    }

    /// Gives `out` the frames that the guest sends, up to `most` of them.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if it was no packet at all.  The driver is broken, and
    /// the device does nothing more until it is started again.
    pub fn send<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        mut out: impl FnMut(&[u8]),
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let [_, Some(queue)] = &mut self.queues else {
            return Ok(NOTHING);
        };
        let mut more = true;
        for _ in 0..most {
            if queue.take(map, rings, &mut self.chain)? {
                if let Some(frame) = read(&self.chain, memory, &mut self.frame)? {
                    out(frame);
                }
                queue.give(rings, &mut self.chain, 0);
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

    /// Gives the guest the frames that wait for it, up to `most` and as far as the driver gave
    /// buffers.  A frame that does not fit in the next chain is lost, and the driver gets the
    /// chain back with nothing in it.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, as for [`Self::send`].
    pub fn receive<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        frames: &mut impl Frames,
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let [Some(queue), _] = &mut self.queues else {
            return Ok(NOTHING);
        };
        let mut more = true;
        for _ in 0..most {
            let Some(frame) = frames.first() else {
                more = false;
                break;
            };
            if queue.take(map, rings, &mut self.chain)? {
                let written = write(&self.chain, memory, frame);
                queue.give(rings, &mut self.chain, written);
                frames.pass();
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

/// Copies what a chain sends, if there is a frame in it.  It is an error if the driver is broken.
fn read<'a, const N: usize>(
    chain: &Chain<N>,
    memory: &mut impl Memory,
    room: &'a mut [u8; LONGEST_FRAME],
) -> Result<Option<&'a [u8]>, Option<Refusal>> {
    let [readable, writable] = [false, true].map(|side| length(chain, side));
    let mut from = Bytes::new(chain, false);
    let mut header = [0; 8];
    from.read(memory, &mut header);
    from.skip(NETWORK_HEADER.saturating_sub(from.passed()));
    let header = Untrusted::new(u64::from_le_bytes(header));
    match sent(header, readable, writable) {
        Sent::Refuse => Err(None),
        Sent::Drop => Ok(None),
        Sent::Frame(length) => {
            let length = usize::try_from(length).unwrap_or(usize::MAX);
            let frame = room.get_mut(..length).ok_or(None)?;
            from.read(memory, frame);
            Ok(Some(frame))
        }
    }
}

/// Copies a frame and its header to a chain, if they fit, and gives how many bytes were written.
fn write<const N: usize>(chain: &Chain<N>, memory: &mut impl Memory, frame: &[u8]) -> u32 {
    let size = u64::try_from(frame.len()).unwrap_or(u64::MAX);
    if !frame_fits(length(chain, true), size) {
        return 0;
    }
    let mut to = Bytes::new(chain, true);
    to.write(memory, &RECEIVED);
    to.write(memory, frame);
    u32::try_from(to.passed()).unwrap_or(0)
}

/// What a queue that the driver did not enable leaves to do.
const NOTHING: Served = Served {
    signal: false,
    more: false,
};
