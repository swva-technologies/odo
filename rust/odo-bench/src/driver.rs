// SPDX-License-Identifier: MIT
//! The driver of a virtio device in one of the bench's own guests, which reaches memory without an MMU
//! and one word at a time.

#![allow(unsafe_code)]

use crate::kernel::{load, store};

/// The devices: where the registers are, where the pool is and how many queues there are.
pub(crate) struct Device {
    pub(crate) registers: u64,
    pub(crate) pool: u64,
    pub(crate) queues: u32,
}

const fn device(registers: u64, pool: u64, queues: u32) -> Device {
    Device {
        registers,
        pool,
        queues,
    }
}

/// All of them, in the order of the monitor's `Virtio::ALL`.  Those of the window have one pool.
pub(crate) const DEVICES: [Device; 9] = [
    device(0x0a00_0000, 0x4000_0000, 1),
    device(0x0a00_1000, 0x4120_0000, 2),
    device(0x0a00_2000, 0x4130_0000, 2),
    device(0x0a00_3000, 0x4140_0000, 2),
    device(0x0a00_4000, 0x4080_0000, 2),
    device(0x0a00_5000, 0x40a0_0000, 2),
    device(0x0a00_6000, 0x40c0_0000, 1),
    device(0x0a00_7000, 0x40e0_0000, 3),
    device(0x0a01_0000, 0x4100_0000, 1),
];

/// Their places there.
pub(crate) const DISK: usize = 0;
pub(crate) const SCREEN: usize = 1;
pub(crate) const NETWORK: usize = 4;
pub(crate) const TERMINAL: usize = 5;
pub(crate) const SOCKET: usize = 7;
pub(crate) const VARIABLES: usize = 8;

/// How much of a pool the guests use for one device.
pub(crate) const POOL: u64 = 0x10_0000;

/// The registers.
pub(crate) const OFFERED: u64 = 0x10;
pub(crate) const OFFERED_HALF: u64 = 0x14;
pub(crate) const TAKEN: u64 = 0x20;
pub(crate) const TAKEN_HALF: u64 = 0x24;
pub(crate) const QUEUE: u64 = 0x30;
pub(crate) const SIZE: u64 = 0x38;
pub(crate) const READY: u64 = 0x44;
pub(crate) const NOTIFY: u64 = 0x50;
pub(crate) const PENDING: u64 = 0x60;
pub(crate) const ACKNOWLEDGE: u64 = 0x64;
pub(crate) const STATUS: u64 = 0x70;
pub(crate) const AREAS: [u64; 3] = [0x80, 0x90, 0xa0];

/// Reads and writes memory, which the devices and the other processor do too.
pub(crate) fn peek(address: u64) -> u64 {
    let value;
    run!("ldr {}, [{}]", out(reg) value, in(reg) address);
    value
}

pub(crate) fn poke(address: u64, value: u64) {
    run!("str {}, [{}]", in(reg) value, in(reg) address);
}

pub(crate) fn peek_half(address: u64) -> u16 {
    let value: u32;
    run!("ldrh {:w}, [{}]", out(reg) value, in(reg) address);
    u16::try_from(value).unwrap_or(0)
}

pub(crate) fn poke_half(address: u64, value: u16) {
    run!("strh {:w}, [{}]", "dmb ish", in(reg) u32::from(value), in(reg) address);
}

/// Where the areas of a queue are: its descriptors, and what each side publishes.  The pages after
/// them are for headers and answers.
pub(crate) const fn areas(pool: u64, queue: u64) -> [u64; 3] {
    let first = pool + queue * 0x4000;
    [first, first + 0x1000, first + 0x2000]
}

/// The registers' writes that start a device whose queues have `size` entries, in their order.
/// `features` is what the driver takes.
pub(crate) fn starting(device: &Device, size: u32, features: u64, mut write: impl FnMut(u64, u32)) {
    let low = |value: u64| u32::try_from(value & 0xffff_ffff).unwrap_or(0);
    for status in [0, 1, 3] {
        write(STATUS, status);
    }
    for (half, value) in [(0, low(features)), (1, low(features >> 32))] {
        write(TAKEN_HALF, half);
        write(TAKEN, value);
    }
    write(STATUS, 11);
    for queue in 0..device.queues {
        write(QUEUE, queue);
        write(SIZE, size);
        for (register, area) in AREAS.into_iter().zip(areas(device.pool, queue.into())) {
            write(register, low(area));
            write(register + 4, low(area >> 32));
        }
        write(READY, 1);
    }
    write(STATUS, 15);
}

/// What a device offers.
pub(crate) fn offered(device: &Device) -> u64 {
    let half = |half| {
        store(device.registers + OFFERED_HALF, half);
        u64::from(load(device.registers + OFFERED))
    };
    half(0) | half(1) << 32
}
