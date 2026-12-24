// SPDX-License-Identifier: GPL-3.0-or-later
//! How a component ends.
//!
//! A component cannot end itself quietly.  It executes a breakpoint, which
//! seLe4n delivers to the thread's fault handler as a user exception, and the
//! thread stays blocked until that handler acts.  The report therefore needs
//! no capability, no message format and no working heap or stack.
//!
//! The breakpoint's number says why: it is the low 16 bits of the syndrome in
//! the fault message.  A thread its handler resumes executes the breakpoint
//! again.

#![forbid(unsafe_code)]

/// The component's main function returned.
pub const RETURNED: u16 = 0x0d00;

/// The component panicked.  The thread's registers say where: the line in
/// `x0`, the column in `x1`, and the address and length of the source file's
/// name in `x2` and `x3`.  The message is not formatted: it could hold a
/// secret, and formatting is code the component does not otherwise need.
pub const PANICKED: u16 = 0x0d01;
