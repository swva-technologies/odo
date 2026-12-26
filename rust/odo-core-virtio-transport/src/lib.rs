// SPDX-License-Identifier: MIT
//! Rust face of the proved core of a virtio device's registers,
//! `Odo.Core.VirtioTransport`.
//!
//! A guest's driver finds a device, agrees features with it and gives it queues through
//! a window of registers.  The monitor keeps a [`Transport`] for each device: it answers
//! the registers, and each write gives an [`Effect`], which says what the device is to be
//! told.  The device learns where a queue is from [`Transport::queue`], which gives only a
//! queue that is enabled, and so one whose size and place were checked.
//!
//! A device is confined to a pool of the guest's RAM, or not.  The transport keeps the pool,
//! so a monitor cannot check a confined device's queues against more than that.
//!
//! A reset of a running device waits for the device: see [`Effect::Release`].
//!
//! `Odo.Refinement.VirtioTransport` states the calls each function here makes, as `read`,
//! `write`, `step` and `line`, and proves over any run of events that they do what
//! `Odo.Spec.VirtioTransport` says.  `odo-core-image` replays whole runs through this face.

#![no_std]

use odo_core_decode::Width;
use odo_core_memory_map::{MemoryMap, Use};
use odo_types::{Ipa, OdoError};
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The feature that has a driver keep to the memory a device can reach,
/// `VIRTIO_F_ACCESS_PLATFORM` (`Odo.Spec.VirtioTransport.accessPlatform`).
const ACCESS_PLATFORM: u64 = 1 << 33;

/// What the monitor fixes about a device with `N` queues.
#[derive(Clone, Copy, Debug)]
pub struct Device<const N: usize> {
    /// The kind of device.
    pub id: u32,
    /// Its vendor.
    pub vendor: u32,
    /// The features offered, one bit each.
    pub offered: u64,
    /// The features a driver must take.  It must take `VERSION_1`, bit 32, in any case.
    pub required: u64,
    /// The largest size of each queue.
    pub limits: [u32; N],
}

/// What the monitor does after a write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Effect {
    /// Nothing.
    None,
    /// Tell the device it was reset.  It was not running, so it holds no queue.
    Reset,
    /// Tell the device it was reset: it must let go of every queue, and then the monitor
    /// calls [`Transport::released`].  Hold the driver's write until then: Linux does not
    /// read the register back before it uses the memory again.
    Release,
    /// Tell the device nothing: it is letting go already.  Hold the driver's write until
    /// [`Transport::released`] here too.
    Wait,
    /// Tell the device it may start.
    Start,
    /// Tell the device there are buffers in this queue.
    Notify(usize),
    /// Tell the device to let go of this queue, and then call [`Transport::stopped`].  Hold
    /// the driver's write until then.
    Stop(usize),
}

/// A queue that the driver enabled: its size is a power of two within the device's
/// limit, and its three areas are aligned and lie in the memory the device can reach.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Queue {
    /// How many descriptors.
    pub size: u32,
    /// The descriptor table.
    pub descriptors: Ipa,
    /// The available ring, which the driver writes.
    pub available: Ipa,
    /// The used ring, which the device writes.
    pub used: Ipa,
}

/// The registers of one device with `N` queues.
#[derive(Clone, Debug)]
pub struct Transport<const N: usize> {
    device: Device<N>,
    /// The pool that the device is confined to, if it is.
    pool: Option<MemoryMap<1>>,
    /// The device's own words, at the core's places 0 to 3.
    words: [u64; 4],
    /// Each queue's words, at the core's places 4 to 7.
    queues: [[u64; 4]; N],
}

impl<const N: usize> Transport<N> {
    /// A device confined to one pool of the guest's RAM, reset.  It offers and requires the
    /// feature that has its driver use the pool alone.
    ///
    /// # Errors
    ///
    /// If the pool is not whole pages inside the address space.
    pub fn confined(mut device: Device<N>, base: Ipa, size: u64) -> Result<Self, OdoError> {
        device.offered |= ACCESS_PLATFORM;
        device.required |= ACCESS_PLATFORM;
        let mut pool = MemoryMap::new();
        pool.add(Use::Ram, base, size)?;
        Ok(Self {
            pool: Some(pool),
            ..Self::exposed(device)
        })
    }

    /// A device that can reach all of the guest's RAM, reset.  Only a machine whose
    /// manifest gives up confinement has one.
    #[must_use]
    pub const fn exposed(device: Device<N>) -> Self {
        Self {
            device,
            pool: None,
            words: [0; 4],
            queues: [[0; 4]; N],
        }
    }

    /// What the guest reads from the register at an offset below `0x100`.  The device's
    /// configuration, which is above, reads as zero here.
    #[must_use]
    pub fn read(&self, offset: Untrusted<u64>, width: Width) -> u64 {
        let [status, halves, turn, _] = self.words;
        let queue = position(turn);
        let [shape, ..] = self.queues.get(queue).copied().unwrap_or_default();
        let device = &self.device;
        linked::odo_core_transport_read(
            open(offset),
            bytes(width),
            status,
            halves,
            turn,
            u64::from(device.vendor) << 32 | u64::from(device.id),
            device.offered,
            self.limit(queue),
            shape,
        )
    }

    /// The guest writes the register at an offset below `0x100`.  A queue must lie in the
    /// device's pool or, if it is not confined, in `guest`, the guest's memory.
    pub fn write<const R: usize>(
        &mut self,
        guest: &MemoryMap<R>,
        offset: Untrusted<u64>,
        width: Width,
        value: Untrusted<u64>,
    ) -> Effect {
        let (offset, value) = (open(offset), open(value));
        let [status, halves, turn, taken] = self.words;
        let place = linked::odo_core_transport_place(offset, bytes(width));
        let put = |old, shape| {
            linked::odo_core_transport_write(offset, value, old, status, halves, shape)
        };
        let selected = position(turn);
        match place {
            0..=3 => {
                if let Some(word) = self.words.get_mut(position(place)) {
                    *word = put(*word, 0);
                }
            }
            4..=7 => {
                if let Some(queue) = self.queues.get_mut(selected) {
                    let [shape, ..] = *queue;
                    if let Some(word) = queue.get_mut(position(place & 3)) {
                        *word = put(*word, shape);
                    }
                }
            }
            8 => {
                let Device {
                    offered, required, ..
                } = self.device;
                let next =
                    linked::odo_core_transport_status(status, value, offered, required, taken);
                self.words = [next & 0xffff, halves, turn, taken];
                let effect = match next >> 16 {
                    0 => return Effect::None,
                    1 => Effect::Reset,
                    2 => return Effect::Start,
                    3 => Effect::Release,
                    _ => Effect::Wait,
                };
                let turn = linked::odo_core_transport_reset(turn);
                self.words = [next & 0xffff, 0, turn, 0];
                self.queues = [[0; 4]; N];
                return effect;
            }
            9 => {
                let limit = self.limit(selected);
                if let Some(queue) = self.queues.get_mut(selected) {
                    let usable = u64::from(match &self.pool {
                        Some(pool) => usable(pool, queue, limit),
                        None => usable(guest, queue, limit),
                    });
                    let [shape, ..] = queue;
                    let stops = linked::odo_core_transport_stops(status, value, *shape);
                    *shape = linked::odo_core_transport_enable(status, value, *shape, usable);
                    if stops == 1 {
                        return Effect::Stop(selected);
                    }
                }
            }
            10 => {
                let index = position(value);
                if let Some([shape, ..]) = self.queues.get(index) {
                    if linked::odo_core_transport_hears(status, *shape) == 1 {
                        return Effect::Notify(index);
                    }
                }
            }
            _ => {}
        }
        Effect::None
    }

    /// The device used a buffer.
    pub fn used_buffer(&mut self) {
        self.signal(0);
    }

    /// The device's configuration changed.
    pub fn configuration_changed(&mut self) {
        self.signal(1);
        let [_, _, turn, _] = &mut self.words;
        *turn = linked::odo_core_transport_renew(*turn);
    }

    /// The device cannot go on until the driver resets it.
    pub fn broken(&mut self) {
        self.signal(2);
    }

    /// The device has let go of every queue, as [`Effect::Release`] asked.  Nothing that it
    /// drives may touch the guest's memory again.
    pub fn released(&mut self) {
        self.signal(3);
    }

    /// The device has let go of one queue, as [`Effect::Stop`] asked.
    pub fn stopped(&mut self, queue: usize) {
        let [status, ..] = self.words;
        if let Some([shape, ..]) = self.queues.get_mut(queue) {
            *shape = linked::odo_core_transport_stopped(status, *shape);
        }
    }

    /// Whether the device's interrupt line is up.
    #[must_use]
    pub fn line(&self) -> bool {
        let [status, ..] = self.words;
        linked::odo_core_transport_line(status) == 1
    }

    /// The features the driver took.  They are agreed once the device may start.
    #[must_use]
    pub fn features(&self) -> u64 {
        let [_, _, _, taken] = self.words;
        taken
    }

    /// A queue, if it is enabled.
    #[must_use]
    pub fn queue(&self, index: usize) -> Option<Queue> {
        let [shape, descriptors, available, used] = *self.queues.get(index)?;
        (shape >> 32 == 1).then(|| Queue {
            size: u32::try_from(shape & 0xffff_ffff).unwrap_or(0),
            descriptors: Ipa::new(descriptors),
            available: Ipa::new(available),
            used: Ipa::new(used),
        })
    }

    /// Records what the device did.
    fn signal(&mut self, cause: u64) {
        let [status, ..] = &mut self.words;
        *status = linked::odo_core_transport_signal(*status, cause);
    }

    /// The largest size of a queue, or 0 if there is none.
    fn limit(&self, queue: usize) -> u64 {
        self.device.limits.get(queue).copied().unwrap_or(0).into()
    }
}

/// Whether the device can use all three areas of a queue
/// (`Refinement.VirtioTransport.Slot.usable`).
fn usable<const R: usize>(map: &MemoryMap<R>, queue: &[u64; 4], limit: u64) -> bool {
    let [shape, descriptors, available, used] = *queue;
    [(0, descriptors), (1, available), (2, used)]
        .into_iter()
        .all(|(which, address)| {
            let length = linked::odo_core_transport_area(which, address, shape, limit);
            let address = Untrusted::new(Ipa::new(address));
            length != 0 && map.buffer(address, Untrusted::new(length)).is_ok()
        })
}

/// The position that the low half of a word gives.
fn position(word: u64) -> usize {
    usize::try_from(word & 0xffff_ffff).unwrap_or(usize::MAX)
}

/// How the core takes a width.
const fn bytes(width: Width) -> u64 {
    match width {
        Width::Byte => 1,
        Width::Half => 2,
        Width::Word => 4,
        Width::Double => 8,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An entropy device.
    const DEVICE: Device<1> = Device {
        id: 4,
        vendor: 0x006f_646f,
        offered: 1 << 32 | 1,
        required: 0,
        limits: [64],
    };

    /// A guest with 64 KiB of RAM and a device that can reach it all.
    fn guest() -> (MemoryMap<1>, Transport<1>) {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(0x4000_0000), 0x1_0000)
            .expect("one region fits");
        (map, Transport::exposed(DEVICE))
    }

    /// Writes each register in turn and gives the last effect.
    fn write_all(
        map: &MemoryMap<1>,
        transport: &mut Transport<1>,
        writes: &[(u64, u64)],
    ) -> Effect {
        let mut effect = Effect::None;
        for &(offset, value) in writes {
            let (offset, value) = (Untrusted::new(offset), Untrusted::new(value));
            effect = transport.write(map, offset, Width::Word, value);
        }
        effect
    }

    /// Agrees features, and then gives a queue at this address.
    fn bring_up(map: &MemoryMap<1>, transport: &mut Transport<1>, table: u64) {
        let writes = [(0x70, 1), (0x70, 3), (0x24, 1), (0x20, 1), (0x70, 11)];
        assert_eq!(write_all(map, transport, &writes), Effect::None);
        let writes = [
            (0x38, 64),
            (0x80, table),
            (0x90, 0x4000_0400),
            (0xa0, 0x4000_0600),
            (0x44, 1),
        ];
        assert_eq!(write_all(map, transport, &writes), Effect::None);
    }

    #[test]
    fn a_driver_brings_a_device_up_and_notifies_it() {
        let (map, mut transport) = guest();
        bring_up(&map, &mut transport, 0x4000_0000);
        assert_eq!(write_all(&map, &mut transport, &[(0x50, 0)]), Effect::None);
        assert_eq!(
            write_all(&map, &mut transport, &[(0x70, 15)]),
            Effect::Start
        );
        assert_eq!(
            write_all(&map, &mut transport, &[(0x50, 0)]),
            Effect::Notify(0)
        );
        assert_eq!(transport.features(), 1 << 32);
        let queue = transport.queue(0).expect("the driver enabled it");
        assert_eq!((queue.size, queue.used.raw()), (64, 0x4000_0600));
        transport.used_buffer();
        assert!(transport.line());
        assert_eq!(write_all(&map, &mut transport, &[(0x64, 1)]), Effect::None);
        assert!(!transport.line());
        assert_eq!(
            write_all(&map, &mut transport, &[(0x70, 0)]),
            Effect::Release
        );
        assert_eq!(transport.queue(0), None);
    }

    #[test]
    fn a_reset_waits_until_the_device_has_let_go() {
        let status = |transport: &Transport<1>| transport.read(Untrusted::new(0x70), Width::Word);
        let (map, mut transport) = guest();
        bring_up(&map, &mut transport, 0x4000_0000);
        assert_eq!(
            write_all(&map, &mut transport, &[(0x70, 15), (0x44, 0)]),
            Effect::Stop(0)
        );
        assert!(transport.queue(0).is_some());
        transport.stopped(0);
        assert_eq!(transport.queue(0), None);
        assert_eq!(
            write_all(&map, &mut transport, &[(0x70, 0)]),
            Effect::Release
        );
        // It is asked once, and no step is taken before it answers.
        assert_eq!(write_all(&map, &mut transport, &[(0x70, 0)]), Effect::Wait);
        assert_eq!(write_all(&map, &mut transport, &[(0x70, 1)]), Effect::None);
        assert_eq!(status(&transport), 64);
        transport.released();
        assert_eq!(status(&transport), 0);
        assert_eq!(write_all(&map, &mut transport, &[(0x70, 0)]), Effect::Reset);
    }

    #[test]
    fn a_confined_device_keeps_to_its_pool() {
        let (map, _) = guest();
        let pool = |base| Transport::confined(DEVICE, Ipa::new(base), 0x1000).expect("a page");
        // The driver that does not take the feature does not get past agreeing.
        let mut transport = pool(0x4000_0000);
        let writes = [(0x70, 1), (0x70, 3), (0x24, 1), (0x20, 1), (0x70, 11)];
        assert_eq!(write_all(&map, &mut transport, &writes), Effect::None);
        assert_eq!(transport.read(Untrusted::new(0x70), Width::Word), 3);
        for (base, enabled) in [(0x4000_0000, true), (0x4000_1000, false)] {
            let mut transport = pool(base);
            let writes = [(0x70, 1), (0x70, 3), (0x24, 1), (0x20, 3), (0x70, 11)];
            assert_eq!(write_all(&map, &mut transport, &writes), Effect::None);
            bring_up(&map, &mut transport, 0x4000_0000);
            assert_eq!(transport.queue(0).is_some(), enabled);
        }
        assert!(Transport::confined(DEVICE, Ipa::new(0x4000_0800), 0x1000).is_err());
    }

    #[test]
    fn a_queue_outside_ram_is_not_enabled() {
        let (map, mut transport) = guest();
        bring_up(&map, &mut transport, 0x4000_fff0);
        assert_eq!(transport.read(Untrusted::new(0x44), Width::Word), 0);
        assert_eq!(transport.queue(0), None);
    }
}
