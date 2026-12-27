// SPDX-License-Identifier: MIT
//! The registers of the guest's disk, and what the monitor passes on to what serves it.

use odo_core_decode::Width;
use odo_core_device_tree::{POOL_SIZE, RAM_BASE};
use odo_core_memory_map::MemoryMap;
use odo_core_virtio_device::{BlockLimits, Configuration};
use odo_core_virtio_transport::{Device, Effect, Queue, Transport};
use odo_types::{OdoError, Untrusted};

/// The most entries that the disk's queue can have.
pub const DISK_QUEUE: usize = 64;

/// The same, as a register says it.
const QUEUE_LIMIT: u32 = 64;

/// The size of the disk's registers and its configuration.
pub(crate) const SIZE: u64 = 0x1000;

/// Where the configuration begins.
const CONFIGURATION: u64 = 0x100;

/// Its one queue.
const REQUESTS: usize = 0;

/// The features of Virtio 1.3 that the disk offers: it says how long a buffer can be, how
/// many a request can have and how big a block is, it can make writes last, and each side
/// names the index it waits for.
const OFFERED: u64 = 1 << 1 | 1 << 2 | 1 << 6 | 1 << 9 | odo_core_virtqueue::EVENT_INDEX | VERSION;

/// The disk follows Virtio 1.
const VERSION: u64 = 1 << 32;

/// What serves the guest's disk.
///
/// It reaches no memory of the guest but the disk's pool, the first [`POOL_SIZE`] bytes of
/// RAM.
pub trait Disk {
    /// The guest's driver agreed to `features` and gave this queue, which may hold requests
    /// already.
    fn start(&mut self, features: u64, queue: &Queue);

    /// There are requests in the queue.
    fn notify(&mut self);

    /// Lets go of the queue, if it has one.  Once this returns, nothing done for an earlier
    /// request touches the guest's memory.
    fn release(&mut self);
}

/// Serves nobody, for a guest without a disk.
#[derive(Clone, Copy, Debug)]
pub struct NoDisk;

impl Disk for NoDisk {
    fn start(&mut self, _: u64, _: &Queue) {}
    fn notify(&mut self) {}
    fn release(&mut self) {}
}

/// The disk as the guest's driver sees it.
#[derive(Clone, Debug)]
pub(crate) struct Registers {
    transport: Transport<1>,
    configuration: Configuration<3>,
}

impl Registers {
    /// A disk of `capacity` sectors of 512 bytes, reset.
    pub(crate) fn new(capacity: u64) -> Result<Self, OdoError> {
        let device = Device {
            id: 2,
            vendor: u32::from_le_bytes(*b"Odo\0"),
            offered: OFFERED,
            required: VERSION,
            limits: [QUEUE_LIMIT],
        };
        Ok(Self {
            transport: Transport::confined(device, RAM_BASE, POOL_SIZE)?,
            configuration: Configuration::block(BlockLimits {
                capacity,
                buffer_limit: 0x1_0000,
                // A request has a header and a status beside its data.
                buffer_count: QUEUE_LIMIT - 2,
                block_size: 512,
            }),
        })
    }

    /// What the guest reads.
    pub(crate) fn read(&self, offset: u64, width: Width) -> u64 {
        match offset.checked_sub(CONFIGURATION) {
            Some(offset) => self.configuration.read(offset, width),
            None => self.transport.read(Untrusted::new(offset), width),
        }
    }

    /// The guest writes.  What the disk must do first is done when this returns, so the
    /// driver goes on only after that.
    pub(crate) fn write<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        offset: u64,
        width: Width,
        value: Untrusted<u64>,
        disk: &mut impl Disk,
    ) {
        // The driver can change nothing in the configuration.
        if offset >= CONFIGURATION {
            return;
        }
        let offset = Untrusted::new(offset);
        match self.transport.write(map, offset, width, value) {
            Effect::None | Effect::Reset => {}
            // A queue is enabled before this or never.
            Effect::Start => {
                if let Some(queue) = self.transport.queue(REQUESTS) {
                    disk.start(self.transport.features(), &queue);
                }
            }
            Effect::Notify(_) => disk.notify(),
            Effect::Stop(queue) => {
                disk.release();
                self.transport.stopped(queue);
            }
            // The disk has let go whenever this returns, so the driver never waits.
            Effect::Release | Effect::Wait => {
                disk.release();
                self.transport.released();
            }
        }
    }

    /// The disk gave back requests, and the driver is to be told.
    pub(crate) fn answered(&mut self) {
        self.transport.used_buffer();
    }

    /// The driver broke the queue's rules, and must reset the disk.
    pub(crate) fn broken(&mut self) {
        self.transport.broken();
    }

    /// Whether its interrupt line is up.
    pub(crate) fn line(&self) -> bool {
        self.transport.line()
    }
}
