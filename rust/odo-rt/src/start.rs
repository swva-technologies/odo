// SPDX-License-Identifier: GPL-3.0-or-later
//! The entry, the stack, and the instructions that stop a component.

#![allow(unsafe_code)]

use core::cell::UnsafeCell;

/// The bytes of a component's stack.  [`crate::entry!`] declares the one
/// there is.
#[repr(C, align(4096))]
#[derive(Debug)]
pub struct Stack<const BYTES: usize>(UnsafeCell<[u8; BYTES]>);

// SAFETY: nothing reads or writes the bytes through this type.  They are
// reached only through the stack pointer of the component's one thread.
unsafe impl<const BYTES: usize> Sync for Stack<BYTES> {}

impl<const BYTES: usize> Stack<BYTES> {
    /// An unused stack.
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        const { assert!(BYTES > 0, "a component needs a stack") };
        Self(UnsafeCell::new([0; BYTES]))
    }
}

#[cfg(target_os = "none")]
mod bare_metal {
    use core::arch::{asm, global_asm};
    use core::panic::PanicInfo;

    use crate::stop::{PANICKED, RETURNED};

    // `x0` passes through to the main function.  A zero frame pointer and link
    // register end the chain of stack frames here.
    global_asm!(
        ".section .text.start, \"ax\"",
        ".global _start",
        "_start:",
        "adrp x9, __stack_top",
        "add x9, x9, :lo12:__stack_top",
        "mov sp, x9",
        "mov x29, xzr",
        "mov x30, xzr",
        "bl odo_component_main",
        "1: brk {returned}",
        "b 1b",
        returned = const RETURNED,
    );

    #[panic_handler]
    fn panicked(info: &PanicInfo<'_>) -> ! {
        let (line, column, file) = info
            .location()
            .map_or((0, 0, ""), |l| (l.line(), l.column(), l.file()));
        // SAFETY: the breakpoint gives control to the fault handler and
        // changes no memory.  If the thread is resumed it repeats, so control
        // never leaves this block.
        unsafe {
            asm!(
                "1: brk {panicked}",
                "b 1b",
                panicked = const PANICKED,
                in("x0") u64::from(line),
                in("x1") u64::from(column),
                in("x2") file.as_ptr(),
                in("x3") file.len(),
                options(noreturn, nostack),
            )
        }
    }
}
