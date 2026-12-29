// SPDX-License-Identifier: MIT
//! What the bench's own guests have in common: how such a guest begins, takes its exceptions, reaches
//! the machine and prints.
//!
//! Each is an arm64 `Image` that runs at EL1 with its MMU off.  The program that has this module gives it
//! `main`, which begins on the first processor, and `interrupted`, which takes an interrupt.

#![allow(unsafe_code)]

use core::arch::global_asm;
use core::fmt::{self, Write};
use core::sync::atomic::AtomicU64;

use crate::guest::{interrupted, main};

// The header of an arm64 `Image`, and the entry behind it.
global_asm!(
    ".section .text.start, \"ax\"",
    ".global _start",
    "_start:",
    "b 1f",
    ".word 0",
    ".quad 0",            // The image goes to the start of a 2 MiB block,
    ".quad __image_size", // needs this much memory,
    ".quad 0xa",          // is little-endian with 4 KiB pages, and may go anywhere.
    ".quad 0, 0, 0",
    ".ascii \"ARM\\x64\"",
    ".word 0",
    // A loader may put it elsewhere than where it was linked, since that depends on the guest's
    // devices.  Then it copies itself, and goes on there.
    "1:",
    "adr x1, _start",
    "ldr x2, =_start",
    "cmp x1, x2",
    "b.eq 5f",
    "mov x3, x2",
    "ldr x4, =__image_file_end",
    "4:",
    "ldp x5, x6, [x1], #16",
    "stp x5, x6, [x3], #16",
    "cmp x3, x4",
    "b.lo 4b",
    "dsb sy",
    "ic iallu",
    "dsb sy",
    "isb",
    "br x2",
    ".ltorg",
    "5:",
    "adrp x1, __stack_top",
    "add x1, x1, :lo12:__stack_top",
    "mov sp, x1",
    "adrp x1, vectors",
    "add x1, x1, :lo12:vectors",
    "msr vbar_el1, x1",
    "isb",
    "adr x1, _start",
    "bl {main}",
    "b .",
    ".text",
    // Every exception from this program itself keeps what it reports, and goes on where
    // X30 says if it was a fetch, or else after the instruction.
    ".balign 2048",
    "vectors:",
    ".rept 5",
    ".balign 128",
    "b 2f",
    ".endr",
    ".balign 128", // An interrupt, at EL1 with its own stack pointer.
    "b 3f",
    ".rept 10",
    ".balign 128",
    "b 2f",
    ".endr",
    "2:",
    "stp x0, x1, [sp, #-16]!",
    "stp x2, x3, [sp, #-16]!",
    "adrp x0, {taken}",
    "add x0, x0, :lo12:{taken}",
    "mrs x1, esr_el1",
    "mrs x2, far_el1",
    "stp x1, x2, [x0]",
    "mrs x2, elr_el1",
    "mrs x3, spsr_el1",
    "stp x2, x3, [x0, #16]",
    "add x2, x2, #4",
    "lsr x1, x1, #26",
    "cmp x1, #0x21",
    "csel x2, x30, x2, eq",
    "msr elr_el1, x2",
    "ldp x2, x3, [sp], #16",
    "ldp x0, x1, [sp], #16",
    "eret",
    "3:",
    "stp x0, x1, [sp, #-176]!",
    "stp x2, x3, [sp, #16]",
    "stp x4, x5, [sp, #32]",
    "stp x6, x7, [sp, #48]",
    "stp x8, x9, [sp, #64]",
    "stp x10, x11, [sp, #80]",
    "stp x12, x13, [sp, #96]",
    "stp x14, x15, [sp, #112]",
    "stp x16, x17, [sp, #128]",
    "stp x18, x30, [sp, #144]",
    "mrs x0, elr_el1",
    "mrs x1, spsr_el1",
    "stp x0, x1, [sp, #160]",
    "bl {interrupted}",
    "ldp x0, x1, [sp, #160]",
    "msr elr_el1, x0",
    "msr spsr_el1, x1",
    "ldp x18, x30, [sp, #144]",
    "ldp x16, x17, [sp, #128]",
    "ldp x14, x15, [sp, #112]",
    "ldp x12, x13, [sp, #96]",
    "ldp x10, x11, [sp, #80]",
    "ldp x8, x9, [sp, #64]",
    "ldp x6, x7, [sp, #48]",
    "ldp x4, x5, [sp, #32]",
    "ldp x2, x3, [sp, #16]",
    "ldp x0, x1, [sp], #176",
    "eret",
    interrupted = sym interrupted,
    main = sym main,
    taken = sym TAKEN,
);

/// What the last exception reported: its syndrome, address, program counter and status.
pub(crate) static TAKEN: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

/// Runs instructions that change nothing but the operands named, and that may trap.
macro_rules! run {
    ($($tokens:tt)*) => {
        // SAFETY: the guest runs alone, and what each use runs changes only its operands,
        // a register that nothing else here relies on, or memory where nothing is.
        unsafe { core::arch::asm!($($tokens)*) }
    };
}

/// Reads a system register.
macro_rules! read {
    ($register:literal) => {{
        let value: u64;
        run!(concat!("mrs {}, ", $register), out(reg) value);
        value
    }};
}

/// Reads a word of a device.
pub(crate) fn load(address: u64) -> u32 {
    let value;
    run!("ldr {:w}, [{}]", out(reg) value, in(reg) address);
    value
}

/// Writes one.
pub(crate) fn store(address: u64, value: u32) {
    run!("str {:w}, [{}]", "dsb sy", in(reg) value, in(reg) address);
}

/// Where the interrupt controller's distributor and the processor's own half of it, the console, the
/// real-time clock and the watchdog are.
pub(crate) const DISTRIBUTOR: u64 = 0x0800_0000;
pub(crate) const INTERFACE: u64 = 0x0801_0000;
pub(crate) const CONSOLE: u64 = 0x0900_0000;
pub(crate) const CLOCK: u64 = 0x0901_0000;
pub(crate) const WATCHDOG: u64 = 0x0902_0000;
/// The registers of the watchdog that say how long the guest has, and that pet it.
pub(crate) const WATCHDOG_TIME: u64 = WATCHDOG + 0x8;
pub(crate) const PET: u64 = WATCHDOG + 0x1000;

/// The console, to print on.
pub(crate) struct Out;

impl Write for Out {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for byte in s.bytes() {
            run!("strb {:w}, [{}]", in(reg) byte, in(reg) CONSOLE);
        }
        Ok(())
    }
}

/// Makes a call to the hypervisor.
pub(crate) fn call(function: u64, x1: u64, x2: u64, x3: u64) -> u64 {
    let answer;
    run!("hvc #0", inout("x0") function => answer, in("x1") x1, in("x2") x2, in("x3") x3);
    answer
}

/// The device tree that a guest begins with.
pub(crate) fn tree_bytes(tree: *const u8) -> Option<&'static [u8]> {
    // SAFETY: the boot protocol puts a device tree here, and its second word is its
    // length.
    let header = unsafe { tree.cast::<[[u8; 4]; 2]>().read() };
    let [magic, length] = header.map(u32::from_be_bytes);
    if magic != 0xd00d_feed {
        return None;
    }
    let length = usize::try_from(length).ok()?;
    // SAFETY: as above.
    let bytes = unsafe { core::slice::from_raw_parts(tree, length) };
    Some(bytes)
}
