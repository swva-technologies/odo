// SPDX-License-Identifier: MIT
//! What the stand-in for the kernel does with the hardware: its entry, the guest's address
//! space, its registers and the way in and out of it, and what the processors share.
//!
//! At most two guests run at a time, and each of their processors on one of the machine's own, so
//! the registers of each at EL1 stay in the hardware while the monitor works.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::cell::UnsafeCell;
use core::ffi::CStr;
use core::fmt::{self, Write};
use core::ops::{Deref, DerefMut};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use Ordering::{Acquire, Relaxed, Release};

/// The guest's general-purpose registers, `X0` to `X30`.
pub(crate) type Registers = [u64; 31];

/// Reads a system register.
macro_rules! read {
    ($register:expr) => {{
        let value: u64;
        // SAFETY: the program runs alone at EL2, and reading these changes nothing.
        unsafe { core::arch::asm!(concat!("mrs {}, ", $register), out(reg) value, options(nomem, nostack)) };
        value
    }};
}
pub(crate) use read;

/// Writes a system register that belongs to the guest, or to what holds the guest.
macro_rules! write {
    ($register:expr, $value:expr) => {{
        let value: u64 = $value;
        // SAFETY: the program runs alone at EL2.  The registers written this way act on the
        // guest alone, which has no memory of this program's.
        unsafe { core::arch::asm!(concat!("msr ", $register, ", {}"), in(reg) value, options(nostack)) };
    }};
}
pub(crate) use write;

// Entry, with one table that maps the first gibibyte of addresses to itself as device
// memory and the second, which holds this program and the guest, as normal write-back
// memory.  The decoder that unpacks a kernel loads eight bytes at any address, which needs
// the MMU, and so do the atomic instructions that the processors' lock is made of.  The first
// processor writes the table, and starts the others at `odo_bench_second` with their numbers.
// Each has 1 MiB of the stack.
global_asm!(
    ".section .text.start, \"ax\"",
    ".global _start",
    "_start:",
    "adrp x0, __own_table",
    "mov x1, #0x405", // A block: attribute 1, accessed, read and write.
    "movk x1, #0x40, lsl #48", // Never executed.
    "mov x2, #0x701", // A block: attribute 0, inner shareable, accessed, read and write.
    "movk x2, #0x4000, lsl #16",
    "stp x1, x2, [x0]",
    "dsb sy",
    "mov x0, #0",
    ".global odo_bench_second",
    "odo_bench_second:",
    "mov x19, x0",
    "adrp x0, __stack_top",
    "add x0, x0, :lo12:__stack_top",
    "sub x0, x0, x19, lsl #20",
    "mov sp, x0",
    "adrp x0, {vectors}",
    "add x0, x0, :lo12:{vectors}",
    "msr vbar_el2, x0",
    "adrp x0, __own_table",
    "msr ttbr0_el2, x0",
    "mov x0, #0xff", // Attribute 0: normal, write-back.  Attribute 1: device.
    "msr mair_el2, x0",
    "mov x0, #0x3519", // 39-bit addresses, 4 KiB granule, cacheable table walks.
    "movk x0, #0x8082, lsl #16", // 40-bit physical addresses, and bits that must be 1.
    "msr tcr_el2, x0",
    "isb",
    "tlbi alle2",
    "dsb sy",
    "isb",
    "mov x0, #0x1835", // MMU and caches on, no check of alignment.
    "movk x0, #0x30c5, lsl #16", // Bits that must be 1.
    "msr sctlr_el2, x0",
    "isb",
    "mov x0, x19",
    "bl {main}",
    "b .",
    ".section .bss.own_table, \"aw\", @nobits",
    ".balign 4096",
    "__own_table: .skip 4096",
    ".text",
    vectors = sym odo_bench_vectors,
    main = sym crate::bare_metal::bench_main,
);

extern "C" {
    /// The exception vectors.
    fn odo_bench_vectors();
    /// Where the processors after the first begin.
    static odo_bench_second: u8;
    /// The end of the first processor's stack.  Those of the others are below it.
    static __stack_top: u8;
    /// Runs the guest until an exception, and says which vector took it.
    fn odo_bench_enter(registers: *mut Registers) -> u64;
}

// The way in saves what a Rust function must find unchanged on this program's stack, and
// the way out takes it from there.  `TPIDR_EL2` holds where the guest's registers go.
global_asm!(
    ".text",
    ".global odo_bench_enter",
    "odo_bench_enter:",
    "stp x29, x30, [sp, #-96]!",
    "stp x19, x20, [sp, #16]",
    "stp x21, x22, [sp, #32]",
    "stp x23, x24, [sp, #48]",
    "stp x25, x26, [sp, #64]",
    "stp x27, x28, [sp, #80]",
    "msr tpidr_el2, x0",
    "ldp x2, x3, [x0, #16]",
    "ldp x4, x5, [x0, #32]",
    "ldp x6, x7, [x0, #48]",
    "ldp x8, x9, [x0, #64]",
    "ldp x10, x11, [x0, #80]",
    "ldp x12, x13, [x0, #96]",
    "ldp x14, x15, [x0, #112]",
    "ldp x16, x17, [x0, #128]",
    "ldp x18, x19, [x0, #144]",
    "ldp x20, x21, [x0, #160]",
    "ldp x22, x23, [x0, #176]",
    "ldp x24, x25, [x0, #192]",
    "ldp x26, x27, [x0, #208]",
    "ldp x28, x29, [x0, #224]",
    "ldr x30, [x0, #240]",
    "ldp x0, x1, [x0]",
    "eret",
    // Out of the guest.  The vector has pushed X0 and X1, and put its number in X1.
    "odo_bench_leave:",
    "mrs x0, tpidr_el2",
    "stp x2, x3, [x0, #16]",
    "stp x4, x5, [x0, #32]",
    "stp x6, x7, [x0, #48]",
    "stp x8, x9, [x0, #64]",
    "stp x10, x11, [x0, #80]",
    "stp x12, x13, [x0, #96]",
    "stp x14, x15, [x0, #112]",
    "stp x16, x17, [x0, #128]",
    "stp x18, x19, [x0, #144]",
    "stp x20, x21, [x0, #160]",
    "stp x22, x23, [x0, #176]",
    "stp x24, x25, [x0, #192]",
    "stp x26, x27, [x0, #208]",
    "stp x28, x29, [x0, #224]",
    "str x30, [x0, #240]",
    "ldp x2, x3, [sp], #16",
    "stp x2, x3, [x0]",
    "mov x0, x1",
    "ldp x19, x20, [sp, #16]",
    "ldp x21, x22, [sp, #32]",
    "ldp x23, x24, [sp, #48]",
    "ldp x25, x26, [sp, #64]",
    "ldp x27, x28, [sp, #80]",
    "ldp x29, x30, [sp], #96",
    "ret",
    ".balign 2048",
    ".global odo_bench_vectors",
    "odo_bench_vectors:",
    // From this program itself.
    ".rept 8",
    ".balign 128",
    "b {fault}",
    ".endr",
    // From the guest, in AArch64 and then in AArch32: an exit is 0 modulo 4, and an
    // interrupt or a system error is not.
    ".set number, 0",
    ".rept 8",
    ".balign 128",
    "stp x0, x1, [sp, #-16]!",
    "mov x1, #number",
    "b odo_bench_leave",
    ".set number, number + 1",
    ".endr",
    fault = sym fault,
);

/// This program itself took an exception.
extern "C" fn fault() -> ! {
    stop(format_args!(
        "bench: exception in the bench: syndrome {:#x}, address {:#x}, at {:#x}",
        read!("esr_el2"),
        read!("far_el2"),
        read!("elr_el2")
    ))
}

/// What made the guest exit.
pub(crate) enum Exit {
    /// An exception that its syndrome describes.
    Synchronous,
    /// An interrupt of this program's.
    Interrupt,
    /// Anything else, by the number of its vector.
    Other(u64),
}

/// Runs the guest until it exits.
pub(crate) fn run(registers: &mut Registers) -> Exit {
    // SAFETY: `odo_bench_enter` keeps to the calling convention, writes only the registers
    // it is given, and the guest can reach no memory of this program's.
    let vector = unsafe { odo_bench_enter(registers) };
    match vector % 4 {
        0 => Exit::Synchronous,
        1 => Exit::Interrupt,
        _ => Exit::Other(vector),
    }
}

/// A translation table.
#[repr(C, align(4096))]
struct Table([AtomicU64; 512]);

impl Table {
    /// One that maps nothing.
    const fn new() -> Self {
        Self([const { AtomicU64::new(0) }; 512])
    }

    /// Where it is.  This program's addresses are the machine's.
    fn address(&self) -> u64 {
        number(core::ptr::from_ref(self).expose_provenance())
    }

    /// Fills the entries from the one numbered `first`.
    fn fill(&self, first: u64, entries: impl Iterator<Item = u64>) {
        let first = usize::try_from(first).unwrap_or(usize::MAX);
        for (to, entry) in self.0.iter().skip(first).zip(entries) {
            to.store(entry, Relaxed);
        }
    }
}

/// An address or a length as a register's 64 bits.  Every one fits.
pub(crate) fn number(word: usize) -> u64 {
    u64::try_from(word).unwrap_or(u64::MAX)
}

/// The most guests that run at a time.
pub(crate) const MOST_GUESTS: usize = 3;

/// A guest's address space: its root, the blocks of its RAM, and the tables down to the pages of
/// its interrupt controller.
struct AddressSpace {
    root: Table,
    blocks: Table,
    device_blocks: Table,
    device_pages: Table,
}

static ADDRESS_SPACES: [AddressSpace; MOST_GUESTS] = [const {
    AddressSpace {
        root: Table::new(),
        blocks: Table::new(),
        device_blocks: Table::new(),
        device_pages: Table::new(),
    }
}; MOST_GUESTS];

/// The address space of a guest.
fn address_space(guest: usize) -> &'static AddressSpace {
    let space = ADDRESS_SPACES.get(guest);
    space.unwrap_or_else(|| stop(format_args!("bench: no guest {guest}")))
}

/// Gives a guest the memory at `physical` as its RAM at `ram`, in blocks of 2 MiB and
/// within the second gibibyte, and the registers at `virtual_cpu` as each processor's half of
/// the interrupt controller at `interface`, 8 KiB within the first.  It has nothing else.
pub(crate) fn give(
    guest: usize,
    ram: u64,
    physical: u64,
    size: u64,
    interface: u64,
    virtual_cpu: u64,
) {
    const BLOCK: u64 = 1 << 21;
    /// A block: normal write-back memory, read and write, inner shareable, accessed.
    const RAM: u64 = 0x7fd;
    /// A page: device memory, read and write, never executed, accessed.
    const DEVICE: u64 = (1 << 54) | 0x4c7;
    let space = address_space(guest);
    let blocks = (0..size / BLOCK).map(|i| (physical + i * BLOCK) | RAM);
    space.blocks.fill(ram % (1 << 30) / BLOCK, blocks);
    let pages = [0, 0x1000].map(|offset| (virtual_cpu + offset) | DEVICE);
    space
        .device_pages
        .fill(interface % BLOCK / 0x1000, pages.into_iter());
    let table = |to: &Table| core::iter::once(to.address() | 3);
    space
        .device_blocks
        .fill(interface / BLOCK, table(&space.device_pages));
    space.root.fill(0, table(&space.device_blocks));
    space.root.fill(ram >> 30, table(&space.blocks));
}

/// Makes this processor a guest's processor number `cpu`: gives it the guest's address space
/// and a counter that is `offset` behind the system's, fixes what the guest may do by itself,
/// and puts its registers at EL1 as a processor's reset leaves them.
pub(crate) fn hold(guest: usize, cpu: u32, offset: u64) {
    let root = address_space(guest).root.address();
    // Its number, from 1 on, keeps its translations apart from the other guest's.
    write!("vttbr_el2", root | (number(guest) + 1) << 48);
    // 39-bit addresses from level 1, 4 KiB granule, cacheable walks, 40-bit physical.
    write!("vtcr_el2", 0x8002_3559);
    // SAFETY: only orders memory and drops translations.
    unsafe {
        asm!(
            "dsb ishst",
            "isb",
            "tlbi vmalls12e1",
            "ic ialluis",
            "dsb ish",
            "isb",
            options(nostack)
        );
    };
    // `VM`, `SWIO`, `FMO`, `IMO`, `AMO`, `TWI`, `TID3`, `TSC`, `TIDCP`, `TACR`, `TSW` and
    // `RW`, as `Odo.Spec.Exit` describes them.
    write!("hcr_el2", 0x807c_203b);
    // `TPMCR`, `TPM`, `TDA`, `TDOSA` and `TDRA`, not `TDE`, and `HPMN` as many as there are.
    write!("mdcr_el2", 0xe60 | ((read!("pmcr_el0") >> 11) & 0x1f));
    // `TTA` and `TAM`, and bits that must be 1.
    write!("cptr_el2", 0x4010_33ff);
    // The physical counter and timer trap.
    write!("cnthctl_el2", 0);
    write!("cntvoff_el2", offset);
    write!("vpidr_el2", read!("midr_el1"));
    write!("vmpidr_el2", 1 << 31 | u64::from(cpu));
    write!("sctlr_el1", 0x30d0_0800);
    write!("cpacr_el1", 0);
    write!("mdscr_el1", 0);
    write!("cntv_ctl_el0", 0);
    write!("cntkctl_el1", 0);
    write!("vbar_el1", 0);
    write!("ttbr0_el1", 0);
    write!("ttbr1_el1", 0);
    write!("tcr_el1", 0);
    write!("mair_el1", 0);
    write!("esr_el1", 0);
    write!("far_el1", 0);
    write!("elr_el1", 0);
    write!("spsr_el1", 0);
    write!("sp_el0", 0);
    write!("sp_el1", 0);
    write!("tpidr_el0", 0);
    write!("tpidrro_el0", 0);
    write!("tpidr_el1", 0);
    write!("contextidr_el1", 0);
}

/// Waits for the instructions before it.
pub(crate) fn isb() {
    // SAFETY: changes nothing.
    unsafe { asm!("isb", options(nostack)) };
}

/// Waits until an interrupt of this program's is pending.
pub(crate) fn wait() {
    // SAFETY: changes nothing.
    unsafe { asm!("dsb sy", "wfi", options(nostack)) };
}

/// Reads a register of a device of QEMU's machine.
pub(crate) fn load(address: u64) -> u32 {
    let value;
    // SAFETY: only `interrupts` and this module call this, with addresses of devices' registers,
    // and no such register is memory that Rust knows of.
    unsafe { asm!("ldr {:w}, [{}]", out(reg) value, in(reg) address, options(nostack)) };
    value
}

/// Writes one.  What it changes is done before the next instruction.
pub(crate) fn store(address: u64, value: u32) {
    // SAFETY: as for `load`.
    unsafe { asm!("str {:w}, [{}]", "dsb sy", in(reg) value, in(reg) address, options(nostack)) };
}

/// The time now by the machine's clock, in seconds since the beginning of 1970.
pub(crate) fn time() -> u64 {
    /// The count of the real-time clock of QEMU's machine.
    const CLOCK: u64 = 0x0901_0000;
    load(CLOCK).into()
}

/// How many ticks the system counts in a second.
pub(crate) fn ticks_per_second() -> u64 {
    read!("cntfrq_el0")
}

/// The serial line of QEMU's machine, whose other end is on the host.
pub(crate) struct Serial {
    /// Where its registers are.
    base: u64,
}

impl Serial {
    /// Turns it on.
    pub(crate) fn open() -> Self {
        // Eight bits, with room for some bytes, then both directions on.
        let base = 0x0900_0000;
        store(base + 0x2c, 0x70);
        store(base + 0x30, 0x301);
        Self { base }
    }

    /// The next byte that came, if there is one.
    pub(crate) fn get(&mut self) -> Option<u8> {
        let empty = load(self.base + 0x18) & 1 << 4 != 0;
        // Above the byte is what went wrong with it.
        (!empty).then(|| load(self.base).to_le_bytes()[0])
    }

    /// Sends a byte, once there is room for it.
    fn put(&mut self, byte: u8) {
        while load(self.base + 0x18) & 1 << 5 != 0 {
            core::hint::spin_loop();
        }
        store(self.base, byte.into());
    }

    /// Sends some.
    pub(crate) fn write(&mut self, text: &[u8]) {
        for &byte in text {
            self.put(byte);
        }
    }
}

/// The system's count.
pub(crate) fn count() -> u64 {
    // The count is not to be an early one.
    isb();
    read!("cntpct_el0")
}

/// The hardware's identification register of the space `op0` 3, `op1` 0, `CRn` 0.
pub(crate) fn identification(crm: u8, op2: u8) -> u64 {
    macro_rules! row {
        ($crm:literal) => {
            match op2 {
                0 => read!(concat!("s3_0_c0_c", $crm, "_0")),
                1 => read!(concat!("s3_0_c0_c", $crm, "_1")),
                2 => read!(concat!("s3_0_c0_c", $crm, "_2")),
                3 => read!(concat!("s3_0_c0_c", $crm, "_3")),
                4 => read!(concat!("s3_0_c0_c", $crm, "_4")),
                5 => read!(concat!("s3_0_c0_c", $crm, "_5")),
                6 => read!(concat!("s3_0_c0_c", $crm, "_6")),
                _ => read!(concat!("s3_0_c0_c", $crm, "_7")),
            }
        };
    }
    match crm {
        1 => row!("1"),
        2 => row!("2"),
        3 => row!("3"),
        4 => row!("4"),
        5 => row!("5"),
        6 => row!("6"),
        _ => row!("7"),
    }
}

/// The bytes that QEMU loaded, or left for the guest, at an address.
///
/// # Safety
///
/// They must be RAM that nothing else uses for as long as the slice lives.
pub(crate) unsafe fn memory(address: u64, length: u64) -> &'static mut [u8] {
    let [address, length] = [address, length].map(|n| usize::try_from(n).unwrap_or(0));
    let start = core::ptr::with_exposed_provenance_mut(address);
    // SAFETY: by the caller's word; any bytes are valid.
    unsafe { core::slice::from_raw_parts_mut(start, length) }
}

/// One access of the guest's RAM: a load gives what it read, and a store has a value.
macro_rules! access {
    ($load:literal, $from:expr) => {{
        let value: u64;
        // SAFETY: `place` found the address in the window, which is RAM by the word of whoever
        // made it.  No reference to it exists, so what the guest does to it meanwhile is no
        // concern of the compiler's.
        unsafe { asm!($load, out(reg) value, in(reg) $from, options(nostack, readonly)) };
        value
    }};
    ($store:literal, $to:expr, $value:expr) => {
        // SAFETY: as for a load.
        unsafe { asm!($store, in(reg) $value, in(reg) $to, options(nostack)) }
    };
}

/// Some RAM that several processors use at once: a guest's own, where it may write while a device
/// serves it, or what is on a screen.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Window {
    address: u64,
    size: u64,
}

impl Window {
    /// The `size` bytes at an address.
    ///
    /// # Safety
    ///
    /// They must be RAM, and nothing in this program may have a reference to them during a call
    /// of [`Self::read`] or [`Self::write`].
    pub(crate) const unsafe fn new(address: u64, size: u64) -> Self {
        Self { address, size }
    }

    /// How many bytes it has.
    pub(crate) const fn size(self) -> u64 {
        self.size
    }

    /// `size` bytes of it from an offset on.
    pub(crate) fn part(self, offset: u64, size: u64) -> Self {
        let length = usize::try_from(size).unwrap_or(usize::MAX);
        Self {
            address: self.place(offset, length),
            size,
        }
    }

    /// Copies bytes from an offset.  Eight at a time are one access, and so are the last two.
    pub(crate) fn read(self, offset: u64, into: &mut [u8]) {
        let mut from = self.place(offset, into.len());
        let (words, rest) = into.as_chunks_mut::<8>();
        for word in words {
            *word = access!("ldr {:x}, [{}]", from).to_le_bytes();
            from += 8;
        }
        let (halves, rest) = rest.as_chunks_mut::<2>();
        for half in halves {
            let [first, second, ..] = access!("ldrh {:w}, [{}]", from).to_le_bytes();
            *half = [first, second];
            from += 2;
        }
        for byte in rest {
            [*byte, ..] = access!("ldrb {:w}, [{}]", from).to_le_bytes();
        }
    }

    /// Copies bytes to an offset, with the same accesses.
    pub(crate) fn write(self, offset: u64, from: &[u8]) {
        let mut to = self.place(offset, from.len());
        let (words, rest) = from.as_chunks::<8>();
        for word in words {
            access!("str {:x}, [{}]", to, u64::from_le_bytes(*word));
            to += 8;
        }
        let (halves, rest) = rest.as_chunks::<2>();
        for half in halves {
            access!("strh {:w}, [{}]", to, u64::from(u16::from_le_bytes(*half)));
            to += 2;
        }
        for byte in rest {
            access!("strb {:w}, [{}]", to, u64::from(*byte));
        }
    }

    /// Where bytes of the window are.  Anything outside of it ends the bench: the cores let
    /// none pass.
    fn place(self, offset: u64, length: usize) -> u64 {
        let length = number(length);
        if offset > self.size || length > self.size - offset {
            stop(format_args!(
                "bench: a device reached for {length} bytes at {offset:#x} of its window"
            ));
        }
        self.address + offset
    }
}

/// Every processor sees the accesses before this ahead of those after it.
pub(crate) fn barrier() {
    // SAFETY: only orders memory.
    unsafe { asm!("dmb ish", options(nostack)) };
}

/// What the processors share.  One at a time has it.
pub(crate) struct Lock<T> {
    taken: AtomicBool,
    value: UnsafeCell<T>,
}

// SAFETY: only the one processor that took the lock reaches the value.
unsafe impl<T: Send> Sync for Lock<T> {}

impl<T> Lock<T> {
    pub(crate) const fn new(value: T) -> Self {
        Self {
            taken: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    /// Waits until no other processor has the value, and takes it.
    pub(crate) fn take(&self) -> Taken<'_, T> {
        while self.taken.swap(true, Acquire) {
            wait_for_event();
        }
        Taken(self)
    }
}

/// The value of a [`Lock`], until this is dropped.
pub(crate) struct Taken<'a, T>(&'a Lock<T>);

impl<T> Deref for Taken<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: this processor has the lock.
        unsafe { &*self.0.value.get() }
    }
}

impl<T> DerefMut for Taken<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: this processor has the lock, and `self` is borrowed for as long.
        unsafe { &mut *self.0.value.get() }
    }
}

impl<T> Drop for Taken<'_, T> {
    fn drop(&mut self) {
        self.0.taken.store(false, Release);
        send_event();
    }
}

/// A number that some processors wait for.
pub(crate) struct Signal(AtomicU64);

impl Signal {
    pub(crate) const fn new() -> Self {
        Self(AtomicU64::new(0))
    }

    /// Counts from 0 again.  Nobody may wait for it.
    pub(crate) fn clear(&self) {
        self.0.store(0, Release);
    }

    /// Counts one more.  Whoever waits for that sees everything done before this.
    pub(crate) fn raise(&self) {
        self.0.fetch_add(1, Release);
        send_event();
    }

    /// Waits until it was raised so many times.
    pub(crate) fn wait_for(&self, times: u64) {
        while self.0.load(Acquire) < times {
            wait_for_event();
        }
    }
}

/// Waits for a moment, or until another processor sends an event.
fn wait_for_event() {
    // SAFETY: changes nothing.
    unsafe { asm!("wfe", options(nostack)) };
}

/// Wakes the processors that wait for an event.
fn send_event() {
    // SAFETY: only orders memory and wakes processors.
    unsafe { asm!("dsb ish", "sev", options(nostack)) };
}

/// Starts processor `cpu` of the machine, which enters this program with that number.
pub(crate) fn start_processor(cpu: u32) {
    /// `CPU_ON`, which QEMU's machine answers in place of a firmware.
    const ON: u64 = 0xc400_0003;
    let entry = number((&raw const odo_bench_second).expose_provenance());
    let answer: u64;
    // SAFETY: the processor begins with a stack of its own.  The call changes no register but
    // those that the calling convention lets it.
    unsafe {
        asm!(
            "smc #0",
            inlateout("x0") ON => answer,
            inlateout("x1") u64::from(cpu) => _,
            inlateout("x2") entry => _,
            inlateout("x3") u64::from(cpu) => _,
            clobber_abi("C"),
        );
    }
    if answer != 0 {
        stop(format_args!(
            "bench: processor {cpu} did not start: {answer:#x}"
        ));
    }
}

/// What the end of a processor's stack holds for as long as the stack does not reach it.
const UNUSED: [u8; 4096] = [0xa5; 4096];

/// The last page that the stack of processor `cpu` may grow to, which it must not reach.
fn stack_end(cpu: u32) -> Window {
    const STACK: u64 = 1 << 20;
    let top = number((&raw const __stack_top).expose_provenance());
    // SAFETY: it is a part of the stack that nothing uses, or `check_stack` ends the bench.
    unsafe { Window::new(top - (u64::from(cpu) + 1) * STACK, number(UNUSED.len())) }
}

/// Marks the end of this processor's stack.
pub(crate) fn mark_stack(cpu: u32) {
    stack_end(cpu).write(0, &UNUSED);
}

/// Ends the bench if this processor's stack reached its end.  One frame that is larger than a page
/// writes to each page that it covers.
pub(crate) fn check_stack(cpu: u32) {
    let mut end = [0; 4096];
    stack_end(cpu).read(0, &mut end);
    if end != UNUSED {
        stop(format_args!("bench: the stack of processor {cpu} is full"));
    }
}

/// Writes memory back past the caches and drops it from them, for a guest whose own caches
/// are off.
pub(crate) fn clean(memory: &mut [u8]) {
    for line in memory.chunks(64) {
        // SAFETY: changes no memory's content.
        unsafe { asm!("dc civac, {}", in(reg) line.as_ptr(), options(nostack)) };
    }
    // SAFETY: only orders memory.
    unsafe { asm!("dsb sy", options(nostack)) };
}

/// The semihosting console.
pub(crate) struct Host;

impl Write for Host {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        s.bytes().for_each(put);
        Ok(())
    }
}

/// Writes one byte to the host's console, by `SYS_WRITEC`.
pub(crate) fn put(byte: u8) {
    semihost(0x03, (&raw const byte).cast());
}

/// Writes a file on the host, by `SYS_OPEN`, `SYS_WRITE` and `SYS_CLOSE`.
pub(crate) fn save(name: &CStr, content: Window) {
    /// To write, in binary.
    const HOW: u64 = 5;
    let word = |pointer: *const u8| number(pointer.expose_provenance());
    let open = [word(name.as_ptr().cast()), HOW, number(name.count_bytes())];
    let file = semihost(0x01, (&raw const open).cast());
    let written = [file, content.address, content.size];
    let left = semihost(0x05, (&raw const written).cast());
    semihost(0x02, (&raw const file).cast());
    if left != 0 {
        stop(format_args!("bench: {name:?} is not written"));
    }
}

/// A file on the host that is there already, open to be read and written.
pub(crate) struct File(u64);

impl File {
    /// Opens it by its name, by `SYS_OPEN`.
    pub(crate) fn open(name: &CStr) -> Option<Self> {
        /// To read and write what is there, in binary.
        const HOW: u64 = 3;
        let name_at = number(name.as_ptr().cast::<u8>().expose_provenance());
        let open = [name_at, HOW, number(name.count_bytes())];
        let file = semihost(0x01, (&raw const open).cast());
        (file != u64::MAX).then_some(Self(file))
    }

    /// Its length in bytes, by `SYS_FLEN`.
    pub(crate) fn length(&self) -> Option<u64> {
        let length = semihost(0x0c, (&raw const self.0).cast());
        (length != u64::MAX).then_some(length)
    }

    /// Reads all of `into` from `at` on, by `SYS_SEEK` and `SYS_READ`.  Whether it could.
    pub(crate) fn read(&mut self, at: u64, into: &mut [u8]) -> bool {
        let place = into.as_mut_ptr().expose_provenance();
        self.seek(at) && self.pass(0x06, place, into.len())
    }

    /// Writes all of `from` from `at` on, by `SYS_SEEK` and `SYS_WRITE`.  Whether it could.
    pub(crate) fn write(&mut self, at: u64, from: &[u8]) -> bool {
        let place = from.as_ptr().expose_provenance();
        self.seek(at) && self.pass(0x05, place, from.len())
    }

    fn seek(&mut self, at: u64) -> bool {
        let block = [self.0, at];
        semihost(0x0a, (&raw const block).cast()) == 0
    }

    /// Passes these bytes.  The answer is how many are left.
    fn pass(&mut self, operation: u64, place: usize, length: usize) -> bool {
        let block = [self.0, number(place), number(length)];
        semihost(operation, (&raw const block).cast()) == 0
    }
}

/// Stops the machine with an exit code, by `SYS_EXIT`.
pub(crate) fn finish(code: u64) -> ! {
    /// `ADP_Stopped_ApplicationExit`.
    const APPLICATION_EXIT: u64 = 0x20026;
    let block = [APPLICATION_EXIT, code];
    loop {
        semihost(0x18, (&raw const block).cast());
    }
}

/// Says why, and stops the machine as failed.
pub(crate) fn stop(why: fmt::Arguments<'_>) -> ! {
    let _ = writeln!(Host, "{why}");
    finish(1)
}

/// Makes one semihosting call, and gives its answer.
fn semihost(operation: u64, argument: *const u8) -> u64 {
    let answer;
    // SAFETY: every caller passes a pointer to a live value of the size that the operation
    // reads.  What such a value names itself is RAM, and is borrowed to be written if the
    // operation writes it.
    unsafe {
        asm!("hlt #0xf000", inout("x0") operation => answer, in("x1") argument, options(nostack));
    }
    answer
}
