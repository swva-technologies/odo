// SPDX-License-Identifier: GPL-3.0-or-later
//! Odo's runtime: the one crate in the workspace that may contain `unsafe`.
//!
//! It owns everything between the seLe4n kernel and safe Rust:
//!
//! - the entry symbol (`_start`) the kernel starts the VMM thread at, and the
//!   [`entry!`] macro a binary uses to name its main function;
//! - the panic policy (`panic = "abort"`; the handler parks the thread);
//! - the kernel interface, re-exported from seLe4n's own crates as [`sys`]
//!   and [`types`], pinned to one seLe4n commit by the workspace.
//!
//! Every `unsafe` block carries a `// SAFETY:` comment
//! (`clippy::undocumented_unsafe_blocks` is denied workspace-wide).

#![no_std]
#![allow(unsafe_code)] // The one crate permitted to; see the crate docs.

pub use sele4n_sys as sys;
pub use sele4n_types as types;

/// Declares the VMM's main function.  Expands to the `odo_main` symbol that
/// the runtime's `_start` calls; on a hosted target it expands to nothing,
/// so the binary's host `main` is used instead.
#[macro_export]
macro_rules! entry {
    ($main:path) => {
        #[cfg(target_os = "none")]
        #[allow(unsafe_code)] // Authored here, in odo-rt: exports the symbol only.
        #[no_mangle]
        extern "Rust" fn odo_main() -> ! {
            let f: fn() -> ! = $main;
            f()
        }
    };
}

#[cfg(target_os = "none")]
mod bare {
    extern "Rust" {
        /// Provided by the binary through [`crate::entry!`].
        fn odo_main() -> !;
    }

    /// The thread entry point seLe4n starts the VMM at.
    #[no_mangle]
    extern "C" fn _start() -> ! {
        // SAFETY: `odo_main` is defined exactly once, by the binary's
        // `entry!` invocation, with the signature declared above; a missing
        // or duplicate definition is a link error, not undefined behaviour.
        unsafe { odo_main() }
    }

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
        // Park the thread.  Reporting the fault to the VMM's supervisor
        // through its fault endpoint is registered debt (see
        // docs/REGISTERED_DEBT.md, "runtime fault reporting").
        loop {
            core::hint::spin_loop();
        }
    }
}
