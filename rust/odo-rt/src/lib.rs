// SPDX-License-Identifier: GPL-3.0-or-later
//! Runtime for a component: a program that runs as a seLe4n user process.
//!
//! - [`entry!`] declares the component's main function and its stack.
//! - [`stop`] is how a component ends, by returning or by a panic.
//! - [`slots`] hands out the empty capability slots a component may fill.
//! - [`shared`] reads and writes memory that another domain can write too.
//! - [`events`] waits for calls and signals, and answers the calls.
//! - [`trace`] sends the console records of what the component does.
//!
//! There is no global allocator, so a component that allocates does not link
//! (decision D18).
//!
//! # Safety
//!
//! `unsafe` is in two modules.  `start` holds the entry, the stack and the
//! instruction that stops the component.  [`shared`] holds the accesses to
//! shared memory.  Every other module forbids it.

#![no_std]

pub mod events;
pub mod shared;
pub mod slots;
pub mod start;
pub mod stop;
pub mod trace;

/// Declares a component's main function and the size of its stack in bytes,
/// which is rounded up to whole pages.
///
/// The function takes the word the component was started with, in `x0`.  When
/// it returns, the component stops ([`stop::RETURNED`]).
///
/// ```ignore
/// odo_rt::entry!(component, stack = 0x4000);
///
/// fn component(argument: u64) {}
/// ```
#[macro_export]
macro_rules! entry {
    ($main:path, stack = $bytes:expr) => {
        const _: () = {
            #[cfg_attr(target_os = "none", unsafe(link_section = ".bss.component_stack"))]
            #[used]
            static STACK: $crate::start::Stack<{ $bytes }> = $crate::start::Stack::new();

            #[unsafe(no_mangle)]
            extern "C" fn odo_component_main(argument: u64) {
                const MAIN: fn(u64) = $main;
                MAIN(argument);
            }
        };
    };
}
