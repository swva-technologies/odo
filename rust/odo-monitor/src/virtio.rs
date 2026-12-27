// SPDX-License-Identifier: MIT
//! The registers of the guest's virtio devices, and what the monitor passes on to what serves
//! them.

use odo_core_decode::Width;
use odo_core_device_tree::{
    Devices, NETWORK_POOL, NETWORK_POOL_SIZE, POOL_SIZE, RAM_BASE, WINDOW_POOL,
};
use odo_core_memory_map::MemoryMap;
use odo_core_virtio_device::{self as fixed, BlockLimits};
use odo_core_virtio_input as input;
use odo_core_virtio_transport::{Device, Effect, Queue, Transport};
use odo_types::{Ipa, LinkAddress, OdoError, Untrusted};

/// The most entries that a device's queue can have.
pub const QUEUE: usize = 64;

/// The same, as a register says it.
const QUEUE_LIMIT: u32 = 64;

/// The most queues that a device has.
pub const QUEUES: usize = 2;

/// The size of a device's registers and its configuration.
pub(crate) const SIZE: u64 = 0x1000;

/// Where the configuration begins.
const CONFIGURATION: u64 = 0x100;

/// Every device follows Virtio 1.
const VERSION: u64 = 1 << 32;

/// The features of Virtio 1.3 that each device offers: that, and each side names the index it
/// waits for.
const COMMON: u64 = odo_core_virtqueue::EVENT_INDEX | VERSION;

/// Those of the disk besides: it says how long a buffer can be, how many a request can have and
/// how big a block is, and it can make writes last.
const OF_DISK: u64 = 1 << 1 | 1 << 2 | 1 << 6 | 1 << 9;

/// Those of the network device: it says how long a packet can be, its address, and that the link is
/// up.  It takes no work off the driver, so nothing in a packet's header is to be done.
const OF_NETWORK: u64 = 1 << 3 | 1 << 5 | 1 << 16;

/// The bytes in the longest packet that the network device takes: those of a frame after its two
/// addresses, its type and the mark of a virtual network.
const LONGEST_PACKET: u16 = 1500;

/// One of the guest's virtio devices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Virtio {
    /// Its disk, with one queue, for requests.
    Disk,
    /// The screen that its window shows, with a queue for pictures and the screen, and one for
    /// the pointer.
    Screen,
    /// Its keyboard, with a queue for events, and one for lights that it does not have.
    Keyboard,
    /// Its pointer, with the same two.
    Pointer,
    /// Its network device, with a queue for frames that it receives, and one for those it sends.
    Network,
}

impl Virtio {
    /// All of them, in the order of their registers and their interrupts.
    pub const ALL: [Self; 5] = [
        Self::Disk,
        Self::Screen,
        Self::Keyboard,
        Self::Pointer,
        Self::Network,
    ];

    /// Its place in that order.
    pub(crate) const fn place(self) -> usize {
        match self {
            Self::Disk => 0,
            Self::Screen => 1,
            Self::Keyboard => 2,
            Self::Pointer => 3,
            Self::Network => 4,
        }
    }

    /// Where its registers are, if the guest has it.
    #[must_use]
    pub const fn registers(self) -> Ipa {
        match self {
            Self::Disk => Ipa::new(0x0a00_0000),
            Self::Screen => Ipa::new(0x0a00_1000),
            Self::Keyboard => Ipa::new(0x0a00_2000),
            Self::Pointer => Ipa::new(0x0a00_3000),
            Self::Network => Ipa::new(0x0a00_4000),
        }
    }

    /// Its interrupt.  The first of those that no processor owns is the console's.
    #[must_use]
    pub const fn interrupt(self) -> u32 {
        match self {
            Self::Disk => 33,
            Self::Screen => 34,
            Self::Keyboard => 35,
            Self::Pointer => 36,
            Self::Network => 37,
        }
    }

    /// Whether a guest with these devices has it.
    pub(crate) const fn is_in(self, devices: Devices) -> bool {
        match self {
            Self::Disk => devices.disk,
            Self::Screen => devices.window != 0,
            Self::Keyboard | Self::Pointer => devices.hears,
            Self::Network => devices.network,
        }
    }
}

/// What serves the guest's virtio devices.
///
/// It reaches no memory of the guest but a device's pool: for the disk the first
/// [`POOL_SIZE`] bytes of RAM, for the network device the [`NETWORK_POOL_SIZE`] from
/// [`NETWORK_POOL`] on, and for the others the window's, from [`WINDOW_POOL`] on.
pub trait Backends {
    /// The guest's driver agreed to `features` and gave these queues, which may hold buffers
    /// already.  It never gives one that is not here now.
    fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; QUEUES]);

    /// There are buffers in one of the device's queues.
    fn notify(&mut self, device: Virtio, queue: usize);

    /// Lets go of the device's queues and of every piece of memory that its driver named.  Once
    /// this returns, nothing done for an earlier request touches the guest's memory.
    fn release(&mut self, device: Virtio);
}

/// Serves nobody, for a guest without virtio devices.
#[derive(Clone, Copy, Debug)]
pub struct NoBackends;

impl Backends for NoBackends {
    fn start(&mut self, _: Virtio, _: u64, _: [Option<Queue>; QUEUES]) {}
    fn notify(&mut self, _: Virtio, _: usize) {}
    fn release(&mut self, _: Virtio) {}
}

/// What a driver reads above a device's registers.
#[derive(Clone, Debug)]
enum Configuration {
    Fixed(fixed::Configuration<3>),
    Network(fixed::Configuration<2>),
    Input(input::Configuration),
}

/// What a guest's devices say of themselves, beyond which of them there are.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Particulars {
    /// How many sectors of 512 bytes its disk has.
    pub sectors: u64,
    /// The address of its network device, which must be the one that the switch knows it by.
    pub address: LinkAddress,
}

/// One device as the guest's driver sees it.
#[derive(Clone, Debug)]
pub(crate) struct Registers {
    device: Virtio,
    transport: Transport<QUEUES>,
    configuration: Configuration,
}

impl Registers {
    /// A device of a guest with these, reset.
    pub(crate) fn new(
        device: Virtio,
        devices: Devices,
        particulars: Particulars,
    ) -> Result<Self, OdoError> {
        let Particulars { sectors, address } = particulars;
        let (id, offered, limits) = match device {
            // The driver finds no second queue.
            Virtio::Disk => (2, COMMON | OF_DISK, [QUEUE_LIMIT, 0]),
            Virtio::Screen => (16, COMMON, [QUEUE_LIMIT; QUEUES]),
            Virtio::Keyboard | Virtio::Pointer => (18, COMMON, [QUEUE_LIMIT; QUEUES]),
            Virtio::Network => (1, COMMON | OF_NETWORK, [QUEUE_LIMIT; QUEUES]),
        };
        let fixed = Device {
            id,
            vendor: u32::from_le_bytes(*b"Odo\0"),
            offered,
            required: VERSION,
            limits,
        };
        let (pool, size) = match device {
            Virtio::Disk => (RAM_BASE, POOL_SIZE),
            Virtio::Network => (NETWORK_POOL, NETWORK_POOL_SIZE),
            Virtio::Screen | Virtio::Keyboard | Virtio::Pointer => (WINDOW_POOL, devices.window),
        };
        let configuration = match device {
            Virtio::Disk => Configuration::Fixed(fixed::Configuration::block(BlockLimits {
                capacity: sectors,
                buffer_limit: 0x1_0000,
                // A request has a header and a status beside its data.
                buffer_count: QUEUE_LIMIT - 2,
                block_size: 512,
            })),
            Virtio::Screen => Configuration::Fixed(fixed::Configuration::screen()),
            Virtio::Keyboard => {
                Configuration::Input(input::Configuration::new(input::Kind::Keyboard))
            }
            Virtio::Pointer => {
                Configuration::Input(input::Configuration::new(input::Kind::Pointer))
            }
            Virtio::Network => {
                Configuration::Network(fixed::Configuration::network(address, LONGEST_PACKET))
            }
        };
        Ok(Self {
            device,
            transport: Transport::confined(fixed, pool, size)?,
            configuration,
        })
    }

    /// What the guest reads.
    pub(crate) fn read(&self, offset: u64, width: Width) -> u64 {
        match (offset.checked_sub(CONFIGURATION), &self.configuration) {
            (Some(offset), Configuration::Fixed(space)) => space.read(offset, width),
            (Some(offset), Configuration::Network(space)) => space.read(offset, width),
            (Some(offset), Configuration::Input(space)) => space.read(offset, width),
            (None, _) => self.transport.read(Untrusted::new(offset), width),
        }
    }

    /// The guest writes.  What the device must do first is done when this returns, so the
    /// driver goes on only after that.
    pub(crate) fn write<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        offset: u64,
        width: Width,
        value: Untrusted<u64>,
        backends: &mut impl Backends,
    ) {
        if let Some(offset) = offset.checked_sub(CONFIGURATION) {
            // The driver can change nothing in the others.
            if let Configuration::Input(space) = &mut self.configuration {
                space.write(offset, width, value);
            }
            return;
        }
        let offset = Untrusted::new(offset);
        let device = self.device;
        match self.transport.write(map, offset, width, value) {
            Effect::None | Effect::Reset => {}
            // A queue is enabled before this or never.
            Effect::Start => {
                let queues = [0, 1].map(|queue| self.transport.queue(queue));
                if queues.iter().any(Option::is_some) {
                    backends.start(device, self.transport.features(), queues);
                }
            }
            Effect::Notify(queue) => backends.notify(device, queue),
            // No device offers to stop one queue and go on with the other, so it may let go of
            // both.
            Effect::Stop(queue) => {
                backends.release(device);
                self.transport.stopped(queue);
            }
            // The device has let go whenever this returns, so the driver never waits.
            Effect::Release | Effect::Wait => {
                backends.release(device);
                self.transport.released();
            }
        }
    }

    /// The device gave buffers back, and the driver is to be told.
    pub(crate) fn answered(&mut self) {
        self.transport.used_buffer();
    }

    /// The driver broke a queue's rules, and must reset the device.
    pub(crate) fn broken(&mut self) {
        self.transport.broken();
    }

    /// Whether its interrupt line is up.
    pub(crate) fn line(&self) -> bool {
        self.transport.line()
    }
}
