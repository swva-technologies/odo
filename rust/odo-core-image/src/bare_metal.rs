// SPDX-License-Identifier: MIT
//! Entry, output, exit and instruction counting for the bare-metal form.
//!
//! It runs alone at EL1, on a machine whose semihosting is enabled, and its count is exact when QEMU runs with `-icount`.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::hint::black_box;
use core::panic::PanicInfo;

use odo_core_decode::Width;
use odo_core_display::{self as display, Display, Request};
use odo_core_distributor::Distributor;
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_windows::{Desk, Place};
use odo_types::{Ipa, Untrusted, VcpuId, VmId};

use crate::replay::Failure;
use crate::{direct, exit_of, exits, faces, hashes, linked, manifests, maps, replay_all, words};

/// The most instructions one call may add to the same decoder written directly
/// in Rust.
const BUDGET: u64 = 16;

/// The most instructions a call to `accept` may cost.  It runs a few times
/// when the system starts, so this only catches a core compiled badly.
const ACCEPT_BUDGET: u64 = 64;

/// The most instructions reading an exit may cost, for a data abort: both of
/// the decoder's functions, and storing all that they say.
const EXIT_BUDGET: u64 = 160;

/// The most instructions finding the device an access is for may cost, among 16.
const SEARCH_BUDGET: u64 = 192;

/// The most instructions finding who draws a pixel may cost, behind 16 windows.
const DRAW_BUDGET: u64 = 640;

/// The most instructions a request to copy a part of a picture may cost for each line of it, if
/// the lines are not whole.
const COPY_BUDGET: u64 = 64;

/// The most instructions hashing may cost for each byte of an image.  Most of
/// it is the 64 rounds of each block, one call each.
const HASH_BUDGET: u64 = 80;

/// The most instructions choosing the next interrupt to offer may cost, for a
/// guest with 4 processors and 256 interrupts, of which one block has some to offer.
const OFFER_BUDGET: u64 = 640;

/// Calls per measurement; the count is exact, so this only has to cover each
/// path in the vectors' proportions.
const CALLS: u64 = 1024;

// The gzip decoder loads and stores eight bytes at any address, which needs normal memory
// with the MMU on.  So one table maps the gibibyte that holds this program to itself, as
// normal write-back memory.
global_asm!(
    ".section .text.start, \"ax\"",
    ".global _start",
    "_start:",
    "adrp x0, __stack_top",
    "add x0, x0, :lo12:__stack_top",
    "mov sp, x0",
    "adrp x0, __table",
    "lsr x2, x0, #30", // The gibibyte that the program is in.
    "lsl x1, x2, #30",
    "add x1, x1, #0x701", // A block: normal, inner shareable, accessed, read and write.
    "str x1, [x0, x2, lsl #3]",
    "dsb sy",
    "msr ttbr0_el1, x0",
    "mov x0, #0xff", // Attribute 0: normal, write-back.
    "msr mair_el1, x0",
    "mov x0, #0x3519", // 39-bit addresses, 4 KiB granule, cacheable table walks.
    "movk x0, #0x80, lsl #16", // No upper half.
    "movk x0, #1, lsl #32", // 36-bit physical addresses.
    "msr tcr_el1, x0",
    "isb",
    "tlbi vmalle1",
    "dsb sy",
    "isb",
    "mov x0, #0x1805", // MMU and caches on, no check of alignment.
    "movk x0, #0x30d0, lsl #16", // Bits that must be 1.
    "msr sctlr_el1, x0",
    "isb",
    "bl {main}",
    "b .",
    ".section .bss.table, \"aw\", @nobits",
    ".balign 4096",
    "__table: .skip 4096",
    ".text",
    main = sym image_main,
);

/// Replays, measures and exits with the result.
extern "C" fn image_main() -> ! {
    let mut out = Console;
    match replay_all() {
        Ok(count) => {
            let _ = writeln!(out, "decode: {count} vectors agree with the specification");
        }
        Err(failure) => {
            let _ = writeln!(out, "decode: {failure:?}");
            exit(1);
        }
    }
    let base = count(|esr| esr);
    let core = count(linked).saturating_sub(base);
    let rust = count(direct::decode).saturating_sub(base);
    let _ = writeln!(
        out,
        "decode: {} instructions per call linked from Lean, {} written in Rust",
        Tenths(core),
        Tenths(rust)
    );
    if base == 0 || core > rust + BUDGET * CALLS {
        let _ = writeln!(out, "decode: over budget, or nothing was counted");
        exit(1);
    }
    for core in &words::CORES {
        match core.replay(core.call) {
            Ok(count) => {
                let _ = writeln!(
                    out,
                    "{}: {count} vectors agree with the specification",
                    core.name
                );
            }
            Err(failure) => {
                let _ = writeln!(out, "{}: {failure:?}", core.name);
                exit(1);
            }
        }
        // A call of no function costs what passing the inputs does.
        let [none, accept] =
            [u64::MAX, 1].map(|f| count(|_| (core.call)(black_box(f), black_box(core.accepted))));
        let cost = accept.saturating_sub(none);
        let _ = writeln!(out, "{}: {} instructions per call", core.name, Tenths(cost));
        if cost == 0 || cost > ACCEPT_BUDGET * CALLS {
            let _ = writeln!(out, "{}: over budget, or nothing was counted", core.name);
            exit(1);
        }
    }
    agreed(
        &mut out,
        "whole manifests",
        manifests::replay(manifests::validate, |_, _| {}),
    );
    agreed(&mut out, "exits", exits::replay(exit_of));
    let exit_cost = count(|esr| exit_of(esr, false)).saturating_sub(base);
    within(&mut out, "exits", exit_cost, EXIT_BUDGET);
    agreed(
        &mut out,
        "whole memory maps",
        maps::replay(maps::access, |_, _| {}),
    );
    let search_cost = search_cost();
    within(&mut out, "whole memory maps", search_cost, SEARCH_BUDGET);
    within(&mut out, "whole desks", draw_cost(), DRAW_BUDGET);
    check_hashes(&mut out);
    for face in &faces::FACES {
        agreed(&mut out, face.name, (face.replay)());
    }
    let offer_cost = offer_cost();
    within(&mut out, "next interrupt", offer_cost, OFFER_BUDGET);
    within(&mut out, "copy, by lines", copy_cost(), COPY_BUDGET);
    exit(0)
}

/// Reports how many of a core's vectors agreed, or stops at the first that
/// does not.
fn agreed(out: &mut Console, name: &str, replayed: Result<usize, Failure>) {
    match replayed {
        Ok(count) => {
            let _ = writeln!(out, "{name}: {count} vectors agree with the specification");
        }
        Err(failure) => {
            let _ = writeln!(out, "{name}: {failure:?}");
            exit(1);
        }
    }
}

/// Reports what [`CALLS`] calls cost and stops if that is over budget.
fn within(out: &mut Console, name: &str, cost: u64, budget: u64) {
    let _ = writeln!(out, "{name}: {} instructions per call", Tenths(cost));
    if cost == 0 || cost > budget * CALLS {
        let _ = writeln!(out, "{name}: over budget, or nothing was counted");
        exit(1);
    }
}

/// What [`CALLS`] accesses to devices cost in a full map of 16, spread over all
/// of them.
fn search_cost() -> u64 {
    let mut map = maps::Map::new();
    for i in 0..16 {
        let added = map.add(Use::Device(i), Ipa::new(u64::from(i) << 13), 0x1000);
        if added.is_err() {
            exit(1);
        }
    }
    let map = black_box(map);
    let of = |i: u64| (i & 15) << 13;
    let base = count(of);
    count(|i| maps::access(&map, of(i), Width::Word, true)).saturating_sub(base)
}

/// What finding the owner of the ground costs [`CALLS`] times over, on a line that 16
/// windows are on.
fn draw_cost() -> u64 {
    let Some(mut desk) = Desk::<16>::new(1920, 1080) else {
        exit(1);
    };
    for i in 0..16 {
        let wanted = Place {
            x: 1000,
            y: 100,
            width: 640,
            height: 480,
        };
        if desk.open(VmId::new(i), wanted).is_err() {
            exit(1);
        }
    }
    let desk = black_box(desk);
    let of = |i: u64| i & 15;
    let base = count(of);
    count(|i| desk.at(of(i), 200).map_or(0, |stretch| stretch.end)).saturating_sub(base)
}

/// What a request to copy the left half of a picture of [`CALLS`] lines costs, without the copies
/// themselves.
fn copy_cost() -> u64 {
    let word = |low: u64, high: u64| low | high << 32;
    let send = |device: &mut Display<1, 64>,
                words: [u64; 7],
                map: &MemoryMap<1>,
                run: &mut dyn FnMut(u64)| {
        let mut bytes = [0; display::REQUEST];
        for (place, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *place = word.to_le_bytes();
        }
        let request = Request::new(Untrusted::new(black_box(bytes)), bytes.len());
        // Pieces of 128 KiB, as Linux attaches them.
        let pieces = (0..).map(|i: u64| {
            let address = Untrusted::new(Ipa::new(i << 17));
            map.buffer(address, Untrusted::new(1 << 17)).ok()
        });
        device.take(display::Queue::Control, &request, pieces, |piece| {
            run(piece.length);
        })
    };
    let mut map = MemoryMap::<1>::new();
    if map.add(Use::Ram, Ipa::new(0), 1 << 23).is_err() {
        exit(1);
    }
    let mut device = Display::<1, 64>::new(1 << 23, 2048, 1024);
    let size = word(2048, CALLS);
    let mut copied = 0;
    for request in [
        [0x101, 0, 0, word(1, 2), size, 0, 0],
        [0x106, 0, 0, word(1, 64), 0, 0, 0],
    ] {
        if send(&mut device, request, &map, &mut |_| ()) != display::Answer::Done {
            exit(1);
        }
    }
    let part = [0x105, 0, 0, 0, word(1024, CALLS), 0, 1];
    let start = retired();
    let answer = send(&mut device, part, &map, &mut |bytes| {
        copied += black_box(bytes);
    });
    let cost = retired().saturating_sub(start);
    if answer != display::Answer::Done || copied != 4096 * CALLS {
        exit(1);
    }
    cost
}

/// What choosing the next interrupt costs [`CALLS`] times over, for a processor
/// that holds one offer while two devices interrupt it.
fn offer_cost() -> u64 {
    let cpu = VcpuId::new(1);
    let Ok(mut guest) = Distributor::<11>::new(4, 256) else {
        exit(1);
    };
    // On, interrupts 40 and 41 enabled, and both sent to processor 1.
    for (offset, value) in [(0, 1), (0x104, 3 << 8), (0x828, 0x0202)] {
        let (offset, value) = (Untrusted::new(offset), Untrusted::new(value));
        if guest.write(cpu, offset, Width::Word, value).is_err() {
            exit(1);
        }
    }
    if guest.set_line(cpu, 40, true).is_err() || guest.set_line(cpu, 41, true).is_err() {
        exit(1);
    }
    let Ok(Some(held)) = guest.next_offer(cpu, &[]) else {
        exit(1);
    };
    let guest = black_box(guest);
    if !matches!(guest.next_offer(cpu, &[held]), Ok(Some(offer)) if offer.interrupt == 41) {
        exit(1);
    }
    count(|_| guest.next_offer(cpu, black_box(&[held]))).saturating_sub(count(|i| i))
}

/// Replays the whole hashes and counts what hashing [`CALLS`] bytes costs.
fn check_hashes(out: &mut Console) {
    agreed(out, "whole hashes", hashes::replay(odo_core_sha256::digest));
    let start = retired();
    black_box(odo_core_sha256::digest_of(black_box(CALLS), black_box));
    let cost = retired().saturating_sub(start);
    let _ = writeln!(out, "whole hashes: {} instructions per byte", Tenths(cost));
    if cost == 0 || cost > HASH_BUDGET * CALLS {
        let _ = writeln!(out, "whole hashes: over budget, or nothing was counted");
        exit(1);
    }
}

/// Instructions retired by [`CALLS`] calls of `f` on data-abort syndromes that
/// differ in their status, access and direction bits, with the loop's own.
#[inline(never)]
fn count<T>(f: impl Fn(u64) -> T) -> u64 {
    let start = retired();
    for i in 0..CALLS {
        // An odd multiplier spreads `i` over the low 25 bits.
        let bits = (i * 0x9e37_79b1) & 0x1ff_ffff;
        black_box(f(black_box(0x9000_0000 | bits)));
    }
    retired().saturating_sub(start)
}

/// A total over [`CALLS`] calls, shown per call to one decimal place.
struct Tenths(u64);

impl fmt::Display for Tenths {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let tenths = self.0 * 10 / CALLS;
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}

/// Starts event counter 0 on instructions retired, if it is not running, and
/// reads it.
fn retired() -> u64 {
    let count: u64;
    // SAFETY: the program runs alone at EL1, so it owns the performance
    // monitor; these registers affect no memory.
    unsafe {
        asm!(
            "msr pmevtyper0_el0, {event}",
            "msr pmcntenset_el0, {one}",
            "msr pmcr_el0, {one}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            event = in(reg) 0x08_u64,
            one = in(reg) 1_u64,
            count = lateout(reg) count,
            options(nomem, nostack),
        );
    }
    count
}

/// The semihosting console.
struct Console;

impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for byte in s.bytes() {
            // `SYS_WRITEC`: write the byte the argument points to.
            semihost(0x03, (&raw const byte).cast());
        }
        Ok(())
    }
}

/// Stops the machine with an exit code, by `SYS_EXIT`.
fn exit(code: u64) -> ! {
    /// `ADP_Stopped_ApplicationExit`.
    const APPLICATION_EXIT: u64 = 0x20026;
    let block = [APPLICATION_EXIT, code];
    loop {
        semihost(0x18, (&raw const block).cast());
    }
}

/// Makes one semihosting call.
fn semihost(operation: u64, argument: *const u8) {
    // SAFETY: both callers pass an operation that only reads, through a
    // pointer to a live local of the size the operation reads.
    unsafe {
        asm!("hlt #0xf000", inout("x0") operation => _, in("x1") argument, options(nostack));
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "{info}");
    exit(1)
}
