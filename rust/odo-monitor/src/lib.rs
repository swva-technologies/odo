// SPDX-License-Identifier: MIT
//! A guest's monitor.
//!
//! [`start::prepare`] puts a guest's images in its RAM and says where its first processor
//! begins.  From then on the kernel runs the guest, and gives the monitor what the guest
//! cannot do by itself: [`Machine::answer`] takes one such exit and says how the guest goes
//! on.
//!
//! The monitor decides nothing on a guest's data.  It asks the proved cores, in an order
//! that this crate states, and moves what they say between them.  It makes no kernel call
//! either: what it needs of the processor that exited it reads through [`Exited`], and what
//! it wants done is its [`Reply`].  So the same code runs over seLe4n's calls and over the
//! stand-in for them in `odo-bench`.
//!
//! Before the guest runs again, or waits, [`Machine::settle`] offers it the interrupts it is
//! to have.
//!
//! A guest has one processor for now, and its timers, its disk and itself interrupt it.

#![no_std]
#![forbid(unsafe_code)]

mod disk;
mod interrupts;
mod machine;
pub mod start;

pub use disk::{Disk, NoDisk, DISK_QUEUE};
pub use interrupts::{Interface, Progress};
pub use machine::{
    Console, End, Exited, Machine, Reply, Unclaimed, CONSOLE_BASE, DISK_BASE, DISTRIBUTOR_BASE,
    INTERFACE_BASE,
};
pub use odo_core_distributor::Offer;
pub use odo_core_virtio_transport::Queue;
