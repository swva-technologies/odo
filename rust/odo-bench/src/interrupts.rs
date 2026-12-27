// SPDX-License-Identifier: MIT
//! What the stand-in for the kernel does with the interrupt controller: the virtual
//! interface of the guest's processor, and three interrupts of its own.
//!
//! The three are level-sensitive, and each is dealt with by what lowers its line.  So
//! this program never acknowledges one: being pending, it ends the guest's turn, or a
//! `WFI` here.

#![allow(unsafe_code)]

use odo_monitor::{Offer, Progress};

use crate::hardware::{isb, load, read, store, wait, write};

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

/// The interrupts that end the guest's turn: it is done with one of its own, the count the
/// monitor asked for is reached, or its virtual timer fired.
const MAINTENANCE: u32 = 25;
const DEADLINE: u32 = 26;
const VIRTUAL_TIMER: u32 = 27;

/// Turns the controller on, for this program and for a guest that begins, whose processor
/// holds no interrupt.
pub(crate) fn begin() {
    store(DISTRIBUTOR, 1);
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

/// Waits for what would end the guest's turn, and says whether anything can.
pub(crate) fn wait_for_end_of_turn() -> bool {
    // A timer that is on and not masked, whether or not it has fired.
    let deadline = read!("cnthp_ctl_el2") & 3 == 1;
    let timer =
        read!("cntv_ctl_el0") & 3 == 1 && load(DISTRIBUTOR + 0x100) >> VIRTUAL_TIMER & 1 == 1;
    if deadline || timer {
        wait();
    }
    deadline || timer
}
