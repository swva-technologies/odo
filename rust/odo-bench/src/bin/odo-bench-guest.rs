// SPDX-License-Identifier: MIT
//! A guest that checks the machine that Odo gives it.
//!
//! It is an arm64 `Image` that runs alone at EL1 with its MMU off, and does what a guest's
//! kernel may do to leave the guest.  Each check prints a line on the development console.
//! The guest ends by the power call that its command line asks for, or stops early and
//! says why, so the bench can tell a failed run by how it ended.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(not(target_os = "none"))]
fn main() {
    println!("run scripts/run_test_bench.sh: this program is a guest");
}

#[cfg(target_os = "none")]
mod guest {
    #![allow(unsafe_code)]

    use core::arch::{asm, global_asm};
    use core::fmt::{self, Write};
    use core::panic::PanicInfo;
    use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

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
        "1:",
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
    static TAKEN: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

    /// Runs instructions that change nothing but the operands named, and that may trap.
    macro_rules! run {
        ($($tokens:tt)*) => {
            // SAFETY: the guest runs alone, and what each use runs changes only its operands,
            // a register that nothing else here relies on, or memory where nothing is.
            unsafe { asm!($($tokens)*) }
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

    /// Where the two halves of the interrupt controller are.
    const DISTRIBUTOR: u64 = 0x0800_0000;
    const INTERFACE: u64 = 0x0801_0000;
    /// The distributor's registers that switch an interrupt on and off, that say which are
    /// pending and active, that say how urgent each is, and that interrupt a processor.
    const ENABLE: u64 = DISTRIBUTOR + 0x100;
    const DISABLE: u64 = DISTRIBUTOR + 0x180;
    const IS_PENDING: u64 = DISTRIBUTOR + 0x200;
    const IS_ACTIVE: u64 = DISTRIBUTOR + 0x300;
    const PRIORITY: u64 = DISTRIBUTOR + 0x400;
    const SEND: u64 = DISTRIBUTOR + 0xf00;
    /// To the processor that writes.
    const ITSELF: u32 = 2 << 24;

    /// About a millisecond, and more than many ways out of the guest and in again take.
    const TICKS: u64 = 100_000;

    /// The real-time clock.
    const CLOCK: u64 = 0x0901_0000;
    /// When QEMU's machine starts, in seconds since the beginning of 1970, by the scripts that
    /// start it.
    const NOW: u32 = 1_800_000_000;

    /// The interrupts of the two timers.
    const VIRTUAL_TIMER: u32 = 27;
    const PHYSICAL_TIMER: u32 = 30;

    /// The watchdog: the registers that switch it on, that say how long the guest has, and what it is,
    /// and the one that pets it.
    const WATCHDOG: u64 = 0x0902_0000;
    const WATCHDOG_TIME: u64 = WATCHDOG + 0x8;
    const WATCHDOG_KIND: u64 = WATCHDOG + 0xfcc;
    const PET: u64 = WATCHDOG + 0x1000;
    const WATCHDOG_INTERRUPT: u32 = 41;

    /// Reads a word of a device.
    fn load(address: u64) -> u32 {
        let value;
        run!("ldr {:w}, [{}]", out(reg) value, in(reg) address);
        value
    }

    /// Writes one.
    fn store(address: u64, value: u32) {
        run!("str {:w}, [{}]", "dsb sy", in(reg) value, in(reg) address);
    }

    /// The interrupts taken since [`listen`], the last in the lowest byte, and whether each
    /// was active when it was taken.
    static ORDER: AtomicU64 = AtomicU64::new(0);
    static ALL_ACTIVE: AtomicU64 = AtomicU64::new(1);
    /// How many more times a timer's interrupt is to leave the timer as it is.
    static LEAVE: AtomicU64 = AtomicU64::new(0);

    /// Takes one interrupt, and switches a timer off that caused it.
    extern "C" fn interrupted() {
        let acknowledged = load(INTERFACE + 0xc);
        let interrupt = acknowledged % 1024;
        ORDER.store(ORDER.load(Relaxed) << 8 | u64::from(interrupt), Relaxed);
        let active = load(IS_ACTIVE) >> (interrupt % 32) & 1;
        ALL_ACTIVE.store(ALL_ACTIVE.load(Relaxed) & u64::from(active), Relaxed);
        let leave = LEAVE.load(Relaxed);
        match interrupt {
            VIRTUAL_TIMER | PHYSICAL_TIMER if leave != 0 => LEAVE.store(leave - 1, Relaxed),
            VIRTUAL_TIMER => run!("msr cntv_ctl_el0, xzr", "isb"),
            PHYSICAL_TIMER => run!("msr cntp_ctl_el0, xzr", "isb"),
            WATCHDOG_INTERRUPT => store(PET, 0),
            _ => {}
        }
        store(INTERFACE + 0x10, acknowledged);
    }

    /// Lets interrupts in for long enough to take those that wait, and says which they were.
    fn listen() -> u64 {
        ORDER.store(0, Relaxed);
        run!("msr daifclr, #2", "isb");
        // Nothing here leaves the guest, so the monitor must have its turn without that.
        let end = read!("cntvct_el0") + TICKS;
        while read!("cntvct_el0") < end {}
        run!("msr daifset, #2", "isb");
        ORDER.load(Relaxed)
    }

    /// Clears the record of the last exception.
    fn forget() {
        for word in &TAKEN {
            word.store(0, Relaxed);
        }
    }

    /// The last exception since [`forget`]: its class, its other syndrome bits, and for
    /// an abort its address.  All are 0 if there was none.
    fn taken() -> (u64, u64, u64) {
        let [syndrome, address, ..] = TAKEN.each_ref().map(|word| word.load(Relaxed));
        let class = syndrome >> 26;
        let address = if matches!(class, FETCH_ABORT | DATA_ABORT) {
            address
        } else {
            0
        };
        (class, syndrome & 0x3ff_ffff, address)
    }

    /// Words that no file holds.
    static ZERO: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];

    /// Where the console is.
    const CONSOLE: u64 = 0x0900_0000;
    /// An address where nothing is.
    const NOTHING: u64 = 0x0a00_0000;

    /// What undefined instructions, aborts of a fetch and of a data access, and `BRK` report.
    const UNDEFINED: u64 = 0x00;
    const FETCH_ABORT: u64 = 0x21;
    const DATA_ABORT: u64 = 0x25;
    const BREAKPOINT: u64 = 0x3c;
    /// What an exception from an instruction of four bytes reports with it.
    const LONG: u64 = 1 << 25;

    struct Out;

    impl Write for Out {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            for byte in s.bytes() {
                run!("strb {:w}, [{}]", in(reg) byte, in(reg) CONSOLE);
            }
            Ok(())
        }
    }

    /// Makes a call to the hypervisor.
    fn call(function: u64, x1: u64, x2: u64, x3: u64) -> u64 {
        let answer;
        run!("hvc #0", inout("x0") function => answer, in("x1") x1, in("x2") x2, in("x3") x3);
        answer
    }

    const VERSION: u64 = 0x8400_0000;
    const SUSPEND: u64 = 0xc400_0001;
    const START: u64 = 0xc400_0003;
    const STATE: u64 = 0xc400_0004;
    const SYSTEM_OFF: u64 = 0x8400_0008;
    const SYSTEM_RESET: u64 = 0x8400_0009;
    const FEATURES: u64 = 0x8400_000a;

    /// A PSCI error, as a call returns it.
    const fn error(code: i64) -> u64 {
        code.cast_unsigned()
    }

    extern "C" fn main(tree: *const u8, start: u64) -> ! {
        let end = Checks { failed: 0 }.all(tree, start);
        loop {
            call(end, 0, 0, 0);
        }
    }

    struct Checks {
        failed: u32,
    }

    impl Checks {
        /// Compares two values, and says so.
        fn same<T: Copy + PartialEq + fmt::Debug>(&mut self, what: &str, found: T, expected: T) {
            if found == expected {
                let _ = writeln!(Out, "guest: ok: {what}");
            } else {
                self.failed += 1;
                let _ = writeln!(Out, "guest: NOT {what}: {found:x?} and not {expected:x?}");
            }
        }

        /// Makes every check that the command line asks for, and gives the power call that
        /// ends the run as the bench expects, or another if a check failed.
        fn all(&mut self, tree: *const u8, start: u64) -> u64 {
            let Some(run) = run_name(tree) else {
                let _ = writeln!(Out, "guest: no command line");
                return SYSTEM_OFF;
            };
            let _ = writeln!(Out, "guest: {run:?}");
            if matches!(run, Run::Stopped) {
                // The bench stops this guest here.
                run!("ldr {:w}, [{}]", out(reg) _, in(reg) NOTHING);
                return SYSTEM_OFF;
            }
            self.start(start);
            if matches!(run, Run::Again) {
                return self.again();
            }
            if matches!(run, Run::Hangs) {
                return self.hangs();
            }
            self.held();
            self.console();
            self.clock();
            self.aborts();
            self.instructions();
            self.identification();
            self.power();
            self.timer();
            self.interrupts();
            self.waits();
            self.same("other registers are kept", kept(), [0; 2]);
            match (run, self.failed) {
                (Run::First, 0) => SYSTEM_RESET,
                (Run::First, _) | (_, 0) => SYSTEM_OFF,
                (_, _) => SYSTEM_RESET,
            }
        }

        fn start(&mut self, start: u64) {
            self.same("the kernel is where it was linked", start, 0x4000_0000);
            self.same("it runs at EL1", read!("currentel"), 4);
            self.same("interrupts are masked", read!("daif"), 0x3c0);
            self.same("the MMU is off", read!("sctlr_el1") & 1, 0);
            self.same("this is processor 0", read!("mpidr_el1"), 1 << 31);
            self.same(
                "memory begins as zeros",
                ZERO.each_ref().map(|word| word.load(Relaxed)),
                [0; 8],
            );
        }

        /// Marks what a guest can change, and asks to be started again.  If a mark of the last time is
        /// there, it does not.
        fn again(&mut self) -> u64 {
            const TIMER: u32 = 1 << VIRTUAL_TIMER;
            /// Where RAM has neither this program nor the device tree, and one word in each page
            /// there.
            const FREE: core::ops::Range<u64> = 0x4800_0000..0x5000_0000;
            let marks = || FREE.step_by(4096).map(|page| page + page / 4096 % 512 * 8);
            let memory = marks().find(|word| {
                let found: u64;
                run!("ldr {}, [{}]", out(reg) found, in(reg) *word);
                found != 0
            });
            self.same("no memory of its last life is left", memory, None);
            self.same("no timer is on", read!("cntv_ctl_el0"), 0);
            self.same("nor an interrupt", load(ENABLE) & TIMER, 0);
            let near = (NOW..NOW + 3600).contains(&load(CLOCK));
            self.same("the clock has the machine's time", near, true);
            let young = read!("cntvct_el0") < read!("cntfrq_el0");
            self.same("it counts from its own beginning", young, true);
            for word in marks() {
                run!("str {}, [{}]", in(reg) word, in(reg) word);
            }
            run!("msr cntv_cval_el0, xzr", "msr cntv_ctl_el0, {}", "isb", in(reg) 1_u64);
            store(ENABLE, TIMER);
            store(CLOCK + 8, 7);
            if self.failed == 0 {
                SYSTEM_RESET
            } else {
                SYSTEM_OFF
            }
        }

        /// Pets its watchdog, is warned by it, and then does nothing more.
        fn hangs(&mut self) -> u64 {
            let time = read!("cntfrq_el0") / 2;
            self.same("the watchdog is off", load(WATCHDOG), 0);
            self.same("it is the first of its kind", load(WATCHDOG_KIND), 0x43b);
            store(DISTRIBUTOR, 1);
            store(INTERFACE + 4, 0xff);
            store(INTERFACE, 1);
            store(ENABLE + 4, 1 << (WATCHDOG_INTERRUPT - 32));
            // To processor 0.
            store(DISTRIBUTOR + 0x828, 1 << 8);
            store(WATCHDOG_TIME, u32::try_from(time).unwrap_or(0));
            store(WATCHDOG, 1);
            let wait = |ticks| {
                let begin = read!("cntvct_el0");
                let mut heard = 0;
                while heard == 0 && read!("cntvct_el0") - begin < ticks {
                    heard = listen();
                }
                (heard, read!("cntvct_el0") - begin)
            };
            let mut heard = 0;
            for _ in 0..4 {
                heard |= wait(time / 3).0;
                store(PET, 0);
            }
            self.same("it says nothing while it is petted", heard, 0);
            // It was petted a moment before this begins to count.
            let (heard, after) = wait(20 * time);
            let expected = (u64::from(WATCHDOG_INTERRUPT), true);
            self.same(
                "and then it warns",
                (heard, after >= time / 10 * 9),
                expected,
            );
            self.same("until it is petted", load(WATCHDOG), 1);
            if self.failed == 0 {
                // No interrupt reaches this guest any more, and it leaves for nothing.
                let begin = read!("cntvct_el0");
                while read!("cntvct_el0") - begin < 20 * time {}
                self.same("a guest that hangs is ended", false, true);
            }
            SYSTEM_OFF
        }

        /// The bench holds this guest for three seconds, which its clock shows and nothing that counts
        /// for it does.
        fn held(&mut self) {
            let second = read!("cntfrq_el0");
            let (begin, clock) = (read!("cntvct_el0"), u64::from(load(CLOCK)));
            // If it did not take long to get here, the time to be held is still to come, and it comes though
            // this leaves the guest for nothing.
            if begin < second / 10 * 9 {
                while read!("cntvct_el0") < 2 * second {}
                let counted = (read!("cntvct_el0") - begin) / second;
                let held = u64::from(load(CLOCK)) - clock >= counted + 2;
                self.same("a guest that never leaves is held", held, true);
            }
            let counted = loop {
                let counted = (read!("cntvct_el0") - begin) / second;
                // Each may be about to count one more.
                if u64::from(load(CLOCK)) - clock >= counted + 2 || counted > 30 {
                    break counted;
                }
            };
            self.same(
                "time stands still while the guest is held",
                counted <= 30,
                true,
            );
            let (before, physical, after) = (
                read!("cntvct_el0"),
                read!("cntpct_el0"),
                read!("cntvct_el0"),
            );
            let between = before <= physical && physical <= after;
            self.same("for the physical count too", between, true);
        }

        fn console(&mut self) {
            const FLAGS: u64 = CONSOLE + 0x18;
            let (byte, half, word, double): (u64, u64, u64, u64);
            run!("ldrb {:w}, [{}]", out(reg) byte, in(reg) FLAGS);
            run!("ldrh {:w}, [{}]", out(reg) half, in(reg) FLAGS);
            run!("ldr {:w}, [{}]", out(reg) word, in(reg) FLAGS);
            run!("ldr {}, [{}]", out(reg) double, in(reg) FLAGS);
            self.same("the console is idle", [byte, half, word, double], [0x90; 4]);
            let (narrow, wide, half): (u64, u64, u64);
            run!("ldrsb {:w}, [{}]", out(reg) narrow, in(reg) FLAGS);
            run!("ldrsb {}, [{}]", out(reg) wide, in(reg) FLAGS);
            run!("ldrsh {}, [{}]", out(reg) half, in(reg) FLAGS);
            let expected = [0xffff_ff90, 0xffff_ffff_ffff_ff90, 0x90];
            self.same(
                "a signed load fills its register",
                [narrow, wide, half],
                expected,
            );
            let mut identity = [0u64; 8];
            for (address, byte) in (CONSOLE + 0xfe0..).step_by(4).zip(&mut identity) {
                run!("ldr {:w}, [{}]", out(reg) *byte, in(reg) address);
            }
            let expected = [0x11, 0x10, 0x14, 0, 0x0d, 0xf0, 0x05, 0xb1];
            self.same("the console is a PL011", identity, expected);
            // A write of the zero register, and one that a load to it answers.
            forget();
            run!("str wzr, [{}]", in(reg) CONSOLE + 0x30);
            run!("ldr wzr, [{}]", in(reg) FLAGS);
            self.same("the zero register is an operand", taken(), (0, 0, 0));
        }

        fn clock(&mut self) {
            // Also in the second run, after the first set its own.
            let now = load(CLOCK);
            let near = (NOW..NOW + 3600).contains(&now);
            self.same("the clock has the machine's time", near, true);
            let identity = [0, 1, 2, 3, 4, 5, 6, 7].map(|n| load(CLOCK + 0xfe0 + 4 * n));
            let expected = [0x31, 0x10, 0x04, 0, 0x0d, 0xf0, 0x05, 0xb1];
            self.same("the clock is a PL031", identity, expected);
            store(CLOCK + 8, 7);
            let set = (7..67).contains(&load(CLOCK));
            self.same("the guest can set it", set, true);
        }

        fn aborts(&mut self) {
            forget();
            run!("ldr {}, [{}]", out(reg) _, in(reg) NOTHING + 8);
            let expected = (DATA_ABORT, LONG | 0x10, NOTHING + 8);
            self.same("a load from nothing aborts", taken(), expected);
            forget();
            run!("strb wzr, [{}]", in(reg) NOTHING + 3);
            let expected = (DATA_ABORT, LONG | 0x50, NOTHING + 3);
            self.same("a store to nothing aborts", taken(), expected);
            forget();
            run!("ldp {}, {}, [{}]", out(reg) _, out(reg) _, in(reg) CONSOLE);
            let expected = (DATA_ABORT, LONG | 0x10, CONSOLE);
            self.same("a device refuses a pair", taken(), expected);
            forget();
            run!("ldr {}, [{}]", out(reg) _, in(reg) 0x5000_0000_u64);
            let expected = (DATA_ABORT, LONG | 0x10, 0x5000_0000);
            self.same("RAM ends where the tree says", taken(), expected);
            forget();
            run!("blr {}", in(reg) NOTHING, out("x30") _);
            let expected = (FETCH_ABORT, LONG | 0x10, NOTHING);
            self.same("a fetch from nothing aborts", taken(), expected);
        }

        fn instructions(&mut self) {
            forget();
            run!("smc #0", out("x0") _);
            self.same("SMC is undefined", taken(), (UNDEFINED, LONG, 0));
            forget();
            run!("mrs {}, pmcr_el0", out(reg) _);
            self.same(
                "a performance monitor is undefined",
                taken(),
                (UNDEFINED, LONG, 0),
            );
            forget();
            run!("mrs {}, s3_0_c15_c2_0", out(reg) _);
            self.same(
                "the processor's own registers are undefined",
                taken(),
                (UNDEFINED, LONG, 0),
            );
            forget();
            run!("brk #7");
            self.same("BRK is the guest's own", taken(), (BREAKPOINT, LONG | 7, 0));
            forget();
            run!("msr mdscr_el1, {}", in(reg) 0x8000_u64);
            run!("msr oslar_el1, xzr");
            self.same("debug registers read as zero", read!("mdscr_el1"), 0);
            self.same("and trap to nobody", taken(), (0, 0, 0));
        }

        fn identification(&mut self) {
            forget();
            let processor = read!("id_aa64pfr0_el1");
            self.same("EL1 is AArch64 alone", processor >> 4 & 0xf, 1);
            self.same("no EL2 and no EL3 are shown", processor >> 8 & 0xff, 0);
            let debug = read!("id_aa64dfr0_el1");
            self.same("no performance monitor is shown", debug >> 8 & 0xf, 0);
            let _ = read!("s3_0_c0_c7_7");
            self.same("every one can be read", taken(), (0, 0, 0));
        }

        fn power(&mut self) {
            self.same("PSCI is 1.1", call(VERSION, 0, 0, 0), 0x1_0001);
            self.same("SUSPEND is there", call(FEATURES, SUSPEND, 0, 0), 0);
            self.same(
                "an unknown call is refused",
                call(0x8400_00ff, 0, 0, 0),
                error(-1),
            );
            self.same("this processor is on", call(STATE, 0, 0, 0), 0);
            let start = call(START, 0, 0x4000_0000, 0);
            self.same("and cannot be started again", start, error(-4));
            let start = call(START, 1, 0x4000_0000, 0);
            self.same("there is no other", start, error(-2));
        }

        fn timer(&mut self) {
            forget();
            let first = read!("cntpct_el0");
            let second = read!("cntpct_el0");
            self.same("the physical count goes up", second > first, true);
            self.same("and began with the guest", first >> 32, 0);
            let (before, physical, after) = (
                read!("cntvct_el0"),
                read!("cntpct_el0"),
                read!("cntvct_el0"),
            );
            let between = before <= physical && physical <= after;
            self.same("the virtual count agrees with it", between, true);
            run!("msr cntp_cval_el0, {}", in(reg) u64::MAX);
            run!("msr cntp_ctl_el0, {}", in(reg) 3_u64);
            self.same("the timer has not fired", read!("cntp_ctl_el0"), 3);
            run!("msr cntp_tval_el0, {}", in(reg) u64::MAX);
            self.same("a time that has passed fires it", read!("cntp_ctl_el0"), 7);
            self.same(
                "it keeps its compare value",
                read!("cntp_cval_el0") <= after * 2,
                true,
            );
            run!("msr cntp_ctl_el0, xzr");
            self.same("the timer traps to nobody", taken(), (0, 0, 0));
        }

        fn interrupts(&mut self) {
            forget();
            let kind = load(DISTRIBUTOR + 4);
            self.same("there are 64 interrupts and one processor", kind, 1);
            store(DISTRIBUTOR, 1);
            store(INTERFACE + 4, 0xff);
            store(INTERFACE, 1);
            let timers = 1 << VIRTUAL_TIMER | 1 << PHYSICAL_TIMER;
            store(ENABLE, timers);
            self.same("nothing has come", listen(), 0);

            run!("msr cntv_cval_el0, xzr", "msr cntv_ctl_el0, {}", "isb", in(reg) 1_u64);
            let expected = u64::from(VIRTUAL_TIMER);
            self.same("the virtual timer interrupts once", listen(), expected);
            run!("msr cntp_cval_el0, xzr", "msr cntp_ctl_el0, {}", in(reg) 1_u64);
            let pending = load(IS_PENDING);
            self.same("a timer is pending", pending, 1 << PHYSICAL_TIMER);
            LEAVE.store(1, Relaxed);
            let expected = u64::from(PHYSICAL_TIMER * 0x101);
            self.same("a line that stays up interrupts again", listen(), expected);

            run!("msr cntp_ctl_el0, {}", in(reg) 1_u64);
            run!("msr cntp_ctl_el0, xzr");
            self.same("a line that drops is taken back", listen(), 0);
            run!("msr cntp_ctl_el0, {}", in(reg) 1_u64);
            store(DISABLE, 1 << PHYSICAL_TIMER);
            self.same("so is one that is switched off", listen(), 0);
            store(ENABLE, 1 << PHYSICAL_TIMER);
            let expected = u64::from(PHYSICAL_TIMER);
            self.same("until it is switched on", listen(), expected);

            store(SEND, ITSELF | 5);
            self.same("the processor interrupts itself", listen(), 5);
            store(PRIORITY, 0x4080_c0f0);
            store(PRIORITY + 4, 0x1020);
            for interrupt in 0..6 {
                store(SEND, ITSELF | interrupt);
            }
            let sent = load(IS_PENDING);
            self.same("six interrupts wait", sent, 0x3f);
            let expected = 0x0504_0302_0100;
            self.same("and the most urgent comes first", listen(), expected);
            store(INTERFACE + 4, 0x80);
            store(SEND, ITSELF | 2);
            self.same("the mask holds one back", listen(), 0);
            store(INTERFACE + 4, 0xff);
            self.same("and lets it in", listen(), 2);

            let after = [load(IS_PENDING), load(IS_ACTIVE)];
            self.same("nothing is left", after, [0, 0]);
            let active = ALL_ACTIVE.load(Relaxed);
            self.same("each was active when it was taken", active, 1);
            self.same("the controller traps to nobody", taken(), (0, 0, 0));
        }

        fn waits(&mut self) {
            // The interrupts stay masked, which does not keep a processor asleep.
            for (what, physical, suspend) in [
                ("the virtual timer ends a wait", false, false),
                ("the physical timer ends a wait", true, false),
                ("a timer ends a standby", true, true),
            ] {
                let end = read!("cntvct_el0") + TICKS;
                if physical {
                    run!("msr cntp_cval_el0, {}", "msr cntp_ctl_el0, {}", in(reg) end, in(reg) 1_u64);
                } else {
                    run!("msr cntv_cval_el0, {}", "msr cntv_ctl_el0, {}", in(reg) end, in(reg) 1_u64);
                }
                run!("isb");
                let answer = if suspend {
                    call(SUSPEND, 0, 0, 0)
                } else {
                    run!("wfi");
                    0
                };
                run!("isb");
                let late = read!("cntvct_el0") >= end;
                let timer = if physical {
                    PHYSICAL_TIMER
                } else {
                    VIRTUAL_TIMER
                };
                let expected = (true, 0, u64::from(timer));
                self.same(what, (late, answer, listen()), expected);
            }
        }
    }

    /// What the bench asks of this run.
    #[derive(Clone, Copy, Debug)]
    enum Run {
        First,
        Second,
        Stopped,
        Again,
        Hangs,
    }

    /// Finds the run's name in the device tree's bytes.
    fn run_name(tree: *const u8) -> Option<Run> {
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
        [
            (Run::First, &b"run=first\0"[..]),
            (Run::Second, b"run=second\0"),
            (Run::Stopped, b"run=stopped\0"),
            (Run::Again, b"run=again\0"),
            (Run::Hangs, b"run=hangs\0"),
        ]
        .into_iter()
        .find(|(_, name)| bytes.windows(name.len()).any(|w| w == *name))
        .map(|(run, _)| run)
    }

    /// Fills every register that a call need not change, calls, and says which bits differ
    /// after it: from `X4` to `X17`, and from `X18` to `X30`.
    fn kept() -> [u64; 2] {
        let (low, high);
        run!(
            "stp x18, x19, [sp, #-32]!",
            "stp x29, x30, [sp, #16]",
            ".irp n, 4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30",
            "mov x\\n, #(\\n * 0x101)",
            ".endr",
            "mov x0, #0x84000000",
            "hvc #0",
            "mov x0, #0",
            "mov x1, #0",
            ".irp n, 4,5,6,7,8,9,10,11,12,13,14,15,16,17",
            "mov x2, #(\\n * 0x101)",
            "eor x2, x2, x\\n",
            "orr x0, x0, x2",
            ".endr",
            ".irp n, 18,19,20,21,22,23,24,25,26,27,28,29,30",
            "mov x2, #(\\n * 0x101)",
            "eor x2, x2, x\\n",
            "orr x1, x1, x2",
            ".endr",
            "ldp x29, x30, [sp, #16]",
            "ldp x18, x19, [sp], #32",
            out("x0") low, out("x1") high, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
            out("x6") _, out("x7") _, out("x8") _, out("x9") _, out("x10") _, out("x11") _,
            out("x12") _, out("x13") _, out("x14") _, out("x15") _, out("x16") _, out("x17") _,
            out("x20") _, out("x21") _, out("x22") _, out("x23") _, out("x24") _, out("x25") _,
            out("x26") _, out("x27") _, out("x28") _,
        );
        [low, high]
    }

    #[panic_handler]
    fn panic(info: &PanicInfo<'_>) -> ! {
        let _ = writeln!(Out, "guest: {info}");
        loop {
            call(SYSTEM_OFF, 0, 0, 0);
        }
    }
}
