// SPDX-License-Identifier: MIT
//! What the stand-in for the kernel does with the interrupt controller: the virtual
//! interface of a guest's processor, and four interrupts of its own.  Every register here is
//! the calling processor's own, but the one that calls another.
//!
//! Three are level-sensitive, and each is dealt with by what lowers its line.  The fourth is
//! another processor's call, which [`heard`] clears.  So this program never acknowledges one:
//! being pending, it ends the guest's turn, or a `WFI` here.

#![allow(unsafe_code)]

use odo_monitor::{Offer, Progress};

use crate::hardware::{count, isb, load, read, store, wait, write};

/// The physical distributor and CPU interface of QEMU's machine.
const DISTRIBUTOR: u64 = 0x0800_0000;
const CPU_INTERFACE: u64 = 0x0801_0000;
/// The control registers of the virtual interface.
const VIRTUAL_INTERFACE: u64 = 0x0803_0000;
/// The registers that the guest is given as its CPU interface.
pub(crate) const VIRTUAL_CPU: u64 = 0x0804_0000;

/// The virtual interface is on, its state, its active priorities and its first list
/// register.
const GICH_HCR: u64 = VIRTUAL_INTERFACE;
const GICH_VMCR: u64 = VIRTUAL_INTERFACE + 0x8;
const GICH_APR: u64 = VIRTUAL_INTERFACE + 0xf0;
const GICH_LR: u64 = VIRTUAL_INTERFACE + 0x100;

/// How many list registers a GIC-400 has.
const LIST_REGISTERS: u64 = 4;
/// The guest has not acknowledged the interrupt.
const PENDING: u32 = 1 << 28;
/// It has.
const ACTIVE: u32 = 1 << 29;
/// Raise the maintenance interrupt when the guest deactivates it.
const TELL: u32 = 1 << 19;

/// The interrupts that end a processor's turn: another calls it, it is done with an interrupt
/// of the guest's, the count the monitor asked for is reached, or its virtual timer fired.
const CALL: u32 = 0;
const MAINTENANCE: u32 = 25;
const DEADLINE: u32 = 26;
const VIRTUAL_TIMER: u32 = 27;

/// Turns the controller on, for this program and for a guest that begins, whose processor
/// holds no interrupt.  Each processor does this for itself.
pub(crate) fn begin() {
    store(DISTRIBUTOR, 1);
    enable(CALL, true);
    enable(MAINTENANCE, true);
    enable(DEADLINE, true);
    store(CPU_INTERFACE + 4, 0xff);
    store(CPU_INTERFACE, 1);
    for register in list_registers() {
        store(register, 0);
    }
    store(GICH_APR, 0);
    store(GICH_VMCR, 0);
    store(GICH_HCR, 1);
}

/// Leaves the interrupts that a processor holds, and resets the rest of its interface, for a
/// guest that starts it again.
pub(crate) fn restart() {
    store(GICH_VMCR, 0);
}

/// Ends the turn, or the wait, of another processor, or this one's next.
pub(crate) fn call(cpu: u32) {
    store(DISTRIBUTOR + 0xf00, 1 << (16 + cpu) | CALL);
}

/// Forgets the calls up to now.  What they were about must be looked at after this.
pub(crate) fn heard() {
    store(DISTRIBUTOR + 0xf10, 0xff);
}

/// Whether a physical interrupt ends the guest's turn.
fn enable(interrupt: u32, on: bool) {
    let register = if on { 0x100 } else { 0x180 };
    store(DISTRIBUTOR + register, 1 << interrupt);
    // An emulated controller remembers a line that was up when it was switched on, also after
    // the line drops.  Nothing here acknowledges it, so it would end every turn from then on.
    // A line that is still up stays pending.
    if on {
        store(DISTRIBUTOR + 0x280, 1 << interrupt);
    }
}

/// The addresses of the list registers.
fn list_registers() -> impl Iterator<Item = u64> {
    (0..LIST_REGISTERS).map(|n| GICH_LR + 4 * n)
}

/// The list register that holds an interrupt.
fn holds(interrupt: u32) -> Option<u64> {
    list_registers().find(|register| {
        let held = load(*register);
        held != 0 && held % 1024 == interrupt
    })
}

/// How far the guest has got with an interrupt.  One that it is done with leaves its list
/// register.
pub(crate) fn progress(interrupt: u32) -> Progress {
    let Some(register) = holds(interrupt) else {
        return Progress::Done;
    };
    let held = load(register);
    if held & ACTIVE != 0 {
        Progress::Active
    } else if held & PENDING != 0 {
        Progress::Offered
    } else {
        store(register, 0);
        Progress::Done
    }
}

/// Puts an interrupt in an empty list register, and says whether there was one.
pub(crate) fn offer(offer: Offer) -> bool {
    let empty = list_registers().find(|register| load(*register) == 0);
    if let Some(register) = empty {
        let priority = u32::from(offer.priority >> 3) << 23;
        let source = offer.source.raw() << 10;
        store(
            register,
            PENDING | priority | TELL | source | offer.interrupt,
        );
    }
    empty.is_some()
}

/// Empties the list register that holds an interrupt.
pub(crate) fn take_back(interrupt: u32) {
    if let Some(register) = holds(interrupt) {
        store(register, 0);
    }
}

/// Whether the guest has an interrupt to acknowledge.
pub(crate) fn offered() -> bool {
    list_registers().any(|register| load(register) & PENDING != 0)
}

/// Whether the guest's virtual timer is on, not masked and past its compare value.
pub(crate) fn virtual_timer() -> bool {
    isb();
    read!("cntv_ctl_el0") & 7 == 5
}

/// Ends the guest's turn, or a wait, at a count, and when its virtual timer fires unless the
/// monitor was told that its line is up.
pub(crate) fn turn_ends_at(count: Option<u64>, told: bool) {
    write!("cnthp_cval_el2", count.unwrap_or(u64::MAX));
    write!("cnthp_ctl_el2", u64::from(count.is_some()));
    enable(VIRTUAL_TIMER, !told);
}

/// Waits until a count, on a processor that runs no guest now.
pub(crate) fn wait_until(at: u64) {
    while count() < at {
        heard();
        turn_ends_at(Some(at), true);
        wait_for_end_of_turn(true);
    }
}

/// Waits for what would end the guest's turn, and says whether anything can.  If it is not
/// `alone`, another processor can.
pub(crate) fn wait_for_end_of_turn(alone: bool) -> bool {
    // A timer that is on and not masked, whether or not it has fired.
    let deadline = read!("cnthp_ctl_el2") & 3 == 1;
    let timer =
        read!("cntv_ctl_el0") & 3 == 1 && load(DISTRIBUTOR + 0x100) >> VIRTUAL_TIMER & 1 == 1;
    let any = deadline || timer || !alone;
    if any {
        wait();
    }
    any
}
