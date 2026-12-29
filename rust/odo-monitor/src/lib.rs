// SPDX-License-Identifier: MIT
//! A guest's monitor.
//!
//! A [`Board`] is what the manifest says that the guest is to find.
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
//! Before a processor runs again, or waits, [`Machine::settle`] offers it the interrupts it is
//! to have.
//!
//! A guest has up to [`MOST_PROCESSORS`] processors, which the kernel runs side by side.  The
//! monitor is one, and takes their exits one at a time.  What it does for one processor can
//! change what another is to be offered, which that one's own part of the hardware holds.  So
//! after each turn the kernel asks [`Machine::is_due`] of the others, and interrupts those that
//! are.

#![no_std]
#![forbid(unsafe_code)]

mod board;
mod interrupts;
mod machine;
pub mod start;
mod virtio;

pub use board::{Board, Unclaimed};
pub use interrupts::{Interface, Progress};
pub use machine::{
    Console, End, Exited, Machine, Reply, Turn, CLOCK_BASE, CONSOLE_BASE, DISTRIBUTOR_BASE,
    INTERFACE_BASE, MOST_PROCESSORS, WATCHDOG_BASE,
};
pub use odo_core_device_tree::Devices;
pub use odo_core_distributor::Offer;
pub use odo_core_virtio_transport::Queue;
pub use virtio::{Backends, Capacity, NoBackends, Virtio, QUEUE, QUEUES};
