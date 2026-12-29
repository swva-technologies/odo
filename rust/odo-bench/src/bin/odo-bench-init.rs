// SPDX-License-Identifier: MIT
//! The first and only program of the Linux that the bench runs as a guest.
//!
//! It checks that Linux has what it needs of the machine: memory, a clock, four processors
//! that go off and on and interrupt each other, a timer for each, a disk that holds what
//! was written before the machine restarted, a console at which somebody types, random numbers, a
//! screen, and a keyboard and a pointer that say what the guest is to hear.  Of two that run side
//! by side each checks its disk, its random numbers, its screen, what it hears and that it can
//! talk with the other, over the network under no address but its own, and over sockets.  Each check writes a line in the kernel's
//! log, which the development console shows.  Then it ends the machine as the command line asks.
//! A failed check ends this program instead, and Linux panics when its first program ends.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(not(target_os = "none"))]
fn main() {
    println!("run scripts/run_linux_guest.py: this program runs in a guest");
}

#[cfg(target_os = "none")]
#[path = "../shown.rs"]
mod shown;

#[cfg(target_os = "none")]
mod init {
    #![allow(unsafe_code)]

    use core::arch::{asm, global_asm};
    use core::ffi::CStr;
    use core::fmt::{self, Write};
    use core::ops::Range;
    use core::panic::PanicInfo;
    use core::ptr::{with_exposed_provenance, with_exposed_provenance_mut};

    use crate::shown::{place, Drawing, ALONE, BESIDE, CHANGED, POINTED};

    // Linux starts a program with its arguments on the stack.
    global_asm!(
        ".text",
        ".global _start",
        "_start:",
        "mov x0, sp",
        "bl {main}",
        "b .",
        main = sym main,
    );

    // The numbers of the calls, for arm64.
    /// The addresses of the two that run side by side, as `guests/linux_beside.toml` has them.
    const ADDRESSES: [[u8; 6]; 2] = [[2, 0x64, 0x6f, 0, 0, 1], [2, 0x64, 0x6f, 0, 0, 2]];

    const CONTROL: usize = 29;
    const MOUNT: usize = 40;
    const OPEN: usize = 56;
    const CLOSE: usize = 57;
    const PIPE: usize = 59;
    const READ: usize = 63;
    const WRITE: usize = 64;
    const READ_AT: usize = 67;
    const WRITE_AT: usize = 68;
    const SYNC: usize = 82;
    const EXIT: usize = 93;
    const SLEEP: usize = 101;
    const CLOCK: usize = 113;
    const PIN: usize = 122;
    const KILL: usize = 129;
    const REBOOT: usize = 142;
    const GETPID: usize = 172;
    const SOCKET: usize = 198;
    const BIND: usize = 200;
    const LISTEN: usize = 201;
    const ACCEPT: usize = 202;
    const CONNECT: usize = 203;
    const CLONE: usize = 220;
    const MMAP: usize = 222;
    const WAIT: usize = 260;
    const LOAD: usize = 273;

    /// Relative to the working directory, which an absolute path ignores.
    const HERE: usize = (-100_isize).cast_unsigned();
    const READ_ONLY: usize = 0;
    const WRITE_ONLY: usize = 1;
    const READ_AND_WRITE: usize = 2;
    const READ_WITHOUT_WAITING: usize = 0x800;
    const SIGNAL_KILL: usize = 9;
    const SIGNAL_CHILD: usize = 17;
    /// What `reboot` wants to see first, and the two ends it is asked for.
    const MAGIC: [usize; 2] = [0xfee1_dead, 672_274_793];
    const RESTART: usize = 0x0123_4567;
    const POWER_OFF: usize = 0x4321_fedc;

    /// Asks Linux for something.
    fn call(number: usize, [first, second, third, fourth, fifth, sixth]: [usize; 6]) -> isize {
        let result;
        // SAFETY: each use below passes addresses only of memory that is there for as long as
        // the call takes and that nothing else uses.  Linux changes no other register.
        unsafe {
            asm!(
                "svc #0",
                in("x8") number,
                inlateout("x0") first => result,
                in("x1") second,
                in("x2") third,
                in("x3") fourth,
                in("x4") fifth,
                in("x5") sixth,
                options(nostack),
            );
        }
        result
    }

    /// The log, one line at a time: each write is a line of its own there.
    struct Log {
        line: [u8; 160],
        used: usize,
    }

    impl Write for Log {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            let end = self.used + text.len();
            self.line
                .get_mut(self.used..end)
                .ok_or(fmt::Error)?
                .copy_from_slice(text.as_bytes());
            self.used = end;
            Ok(())
        }
    }

    /// Writes a line in the kernel's log.
    fn say(text: fmt::Arguments<'_>) {
        let mut log = Log {
            line: [0; 160],
            used: 0,
        };
        // A line that is too long is cut.  Linux shows one that does not end only when the next begins.
        let _ = log.write_fmt(format_args!("{text}\n"));
        let file = open(c"/dev/kmsg", WRITE_ONLY);
        call(
            WRITE,
            [
                file,
                log.line.as_ptr().expose_provenance(),
                log.used,
                0,
                0,
                0,
            ],
        );
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
    }

    /// Ends this program, which Linux does not survive.
    fn fail(text: fmt::Arguments<'_>) -> ! {
        say(format_args!("init: FAILED: {text}"));
        loop {
            call(EXIT, [1, 0, 0, 0, 0, 0]);
        }
    }

    #[panic_handler]
    fn panicked(info: &PanicInfo<'_>) -> ! {
        fail(format_args!("{info}"))
    }

    /// Holds a check.
    fn check(what: &str, holds: bool) {
        if !holds {
            fail(format_args!("{what}"));
        }
        say(format_args!("init: ok: {what}"));
    }

    fn open(path: &CStr, how: usize) -> usize {
        // A failure is no file's number, and the next call refuses it.
        call(
            OPEN,
            [HERE, path.as_ptr().expose_provenance(), how, 0, 0, 0],
        )
        .cast_unsigned()
    }

    /// Writes a few bytes to a file, and says whether it took them.
    fn write(path: &CStr, content: &[u8]) -> bool {
        let file = open(path, WRITE_ONLY);
        let from = content.as_ptr().expose_provenance();
        let written = call(WRITE, [file, from, content.len(), 0, 0, 0]);
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
        written == content.len().cast_signed()
    }

    /// Puts one of the kernel's own file systems in a directory.
    fn mount(kind: &CStr, directory: &CStr) -> bool {
        let [kind, directory] = [kind, directory].map(|text| text.as_ptr().expose_provenance());
        call(MOUNT, [kind, directory, kind, 0, 0, 0]) == 0
    }

    /// The start of a file, as much as there is room for.
    fn read<'a>(path: &CStr, room: &'a mut [u8]) -> &'a [u8] {
        let file = open(path, READ_ONLY);
        let mut length = 0;
        while let Some(rest) = room.get_mut(length..).filter(|rest| !rest.is_empty()) {
            let more = call(
                READ,
                [
                    file,
                    rest.as_mut_ptr().expose_provenance(),
                    rest.len(),
                    0,
                    0,
                    0,
                ],
            );
            match usize::try_from(more) {
                Ok(more @ 1..) => length += more,
                _ => break,
            }
        }
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
        room.get(..length).unwrap_or_default()
    }

    /// Nanoseconds since Linux began to count.
    fn now() -> u64 {
        const MONOTONIC: usize = 1;
        let mut time = [0_u64; 2];
        call(
            CLOCK,
            [MONOTONIC, time.as_mut_ptr().expose_provenance(), 0, 0, 0, 0],
        );
        let [seconds, nanoseconds] = time;
        seconds * 1_000_000_000 + nanoseconds
    }

    const MILLISECOND: u64 = 1_000_000;

    /// Sleeps for less than a second.
    fn sleep(nanoseconds: u64) {
        let time = [0, nanoseconds];
        call(SLEEP, [time.as_ptr().expose_provenance(), 0, 0, 0, 0, 0]);
    }

    /// How many processors the machine has.
    const PROCESSORS: usize = 4;

    /// Runs this program, and those it starts from now on, on one processor.
    fn pin(processor: usize) -> bool {
        let set = 1_usize << processor;
        let at = (&raw const set).expose_provenance();
        call(PIN, [0, size_of_val(&set), at, 0, 0, 0]) == 0
    }

    /// The line of `/proc/interrupts` that ends with a name.
    fn interrupt_line<'a>(name: &[u8], room: &'a mut [u8; 8192]) -> &'a [u8] {
        read(c"/proc/interrupts", room)
            .split(|byte| *byte == b'\n')
            .find(|line| line.ends_with(name))
            .unwrap_or_default()
    }

    /// A decimal number at the start of some bytes, after any spaces.
    fn number(bytes: &[u8]) -> u64 {
        bytes
            .trim_ascii_start()
            .iter()
            .take_while(|byte| byte.is_ascii_digit())
            .fold(0, |number, digit| number * 10 + u64::from(digit - b'0'))
    }

    /// How many of the interrupts of that name each processor took, as Linux counted them.
    fn interrupts(name: &[u8]) -> [u64; PROCESSORS] {
        let mut room = [0; 8192];
        let mut words = interrupt_line(name, &mut room)
            .split(|byte| *byte == b' ')
            .filter(|word| !word.is_empty())
            .skip(1);
        [(); PROCESSORS].map(|()| words.next().map_or(0, number))
    }

    /// Whether each processor took at least so many interrupts of that name since `before`.
    fn took(name: &[u8], before: [u64; PROCESSORS], least: u64) -> bool {
        interrupts(name)
            .iter()
            .zip(before)
            .all(|(now, before)| *now >= before + least)
    }

    /// Whether each processor but the first said its own number when it came up.  Linux writes
    /// in its log what the processor's identification register holds.
    fn numbers_are_their_own() -> bool {
        let file = open(c"/dev/kmsg", READ_WITHOUT_WAITING);
        let mut room = [0_u8; 2048];
        let mut seen = [true, false, false, false];
        // Each read gives one line.
        while let Ok(length @ 1..) = usize::try_from(call(
            READ,
            [
                file,
                room.as_mut_ptr().expose_provenance(),
                room.len(),
                0,
                0,
                0,
            ],
        )) {
            let line = str::from_utf8(room.get(..length).unwrap_or_default()).unwrap_or_default();
            if let Some((_, number)) = line.split_once(": Booted secondary processor 0x") {
                let number = number.split(' ').next().unwrap_or_default();
                let number = usize::from_str_radix(number, 16).unwrap_or(usize::MAX);
                if let Some(seen) = seen.get_mut(number) {
                    *seen = true;
                }
            }
        }
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
        seen == [true; PROCESSORS]
    }

    /// Switches each processor but the first off and on again.
    fn go_off_and_on() -> bool {
        [
            c"/sys/devices/system/cpu/cpu1/online",
            c"/sys/devices/system/cpu/cpu2/online",
            c"/sys/devices/system/cpu/cpu3/online",
        ]
        .iter()
        .all(|online| {
            [b"0\n", b"1\n"].iter().all(|state| {
                let mut room = [0; 4];
                write(online, *state) && read(online, &mut room) == *state
            })
        })
    }

    /// Sends a byte around the processors so many times.  Each waits for it, and the one that
    /// passes it on wakes the next with an interrupt.
    fn pass_around(rounds: usize) -> bool {
        let mut pipes = [[0_u32; 2]; PROCESSORS];
        let made = pipes.iter_mut().all(|pipe| {
            let at = pipe.as_mut_ptr().expose_provenance();
            call(PIPE, [at, 0, 0, 0, 0, 0]) == 0
        });
        let end = |number: usize, side: usize| {
            let pipe = pipes.get(number % PROCESSORS);
            pipe.and_then(|pipe| pipe.get(side))
                .and_then(|file| usize::try_from(*file).ok())
                .unwrap_or(usize::MAX)
        };
        let byte = 0_u8;
        let at = (&raw const byte).expose_provenance();
        let pass = |number| call(WRITE, [end(number + 1, 1), at, 1, 0, 0, 0]) == 1;
        let wait = |number| {
            let mut room = 0_u8;
            let to = (&raw mut room).expose_provenance();
            call(READ, [end(number, 0), to, 1, 0, 0, 0]) == 1
        };
        let mut children = [None; PROCESSORS];
        for (number, child) in children.iter_mut().enumerate().skip(1) {
            *child = start(|| pin(number) && (0..rounds).all(|_| wait(number) && pass(number)));
        }
        let around = made && pin(0) && (0..rounds).all(|_| pass(0) && wait(0));
        around
            && children
                .into_iter()
                .skip(1)
                .all(|child| child.is_some_and(ended_well))
    }

    /// Starts a copy of this program that does one thing, and gives its number.
    fn start(body: impl FnOnce() -> bool) -> Option<usize> {
        match call(CLONE, [SIGNAL_CHILD, 0, 0, 0, 0, 0]) {
            0 => {
                let done = body();
                loop {
                    call(EXIT, [usize::from(!done), 0, 0, 0, 0, 0]);
                }
            }
            child => usize::try_from(child).ok(),
        }
    }

    /// Waits until a copy ends, and says whether it did what it was to do.
    fn ended_well(child: usize) -> bool {
        let mut status = u32::MAX;
        let to = (&raw mut status).expose_provenance();
        call(WAIT, [child, to, 0, 0, 0, 0]) == child.cast_signed() && status == 0
    }

    /// Writes 64 MiB of memory that was not there before, and reads it back.
    fn memory_holds() -> bool {
        const SIZE: usize = 64 << 20;
        const READ_WRITE: usize = 3;
        const PRIVATE_AND_EMPTY: usize = 0x22;
        let no_file = usize::MAX;
        let at = call(MMAP, [0, SIZE, READ_WRITE, PRIVATE_AND_EMPTY, no_file, 0]);
        let Ok(at @ 1..) = usize::try_from(at) else {
            return false;
        };
        // SAFETY: Linux gave this program these zeroed pages, and nothing else uses them.
        let words = unsafe {
            core::slice::from_raw_parts_mut(with_exposed_provenance_mut::<usize>(at), SIZE / 8)
        };
        let value = |n: usize| n.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        for (n, word) in words.iter_mut().enumerate() {
            *word = value(n);
        }
        words.iter().enumerate().all(|(n, word)| *word == value(n))
    }

    /// The size of what a guest may write of its disk, which is all of it or its beginning, and of the
    /// piece that is read or written at once.
    const DISK_SIZE: usize = 4 << 20;
    const PIECE: usize = 1 << 14;

    /// Of the first part of the disk that each of two side by side has: its first sector and how
    /// many it has.  Then the first sector of its second part.
    const LEFT: (usize, usize, usize) = (0, 3000, 9000);
    const RIGHT: (usize, usize, usize) = (14_192, 2192, 3000);

    /// What two side by side both start from, which is the last part of each one's disk: its first
    /// sector and its size.  Left only reads it, and right finds what it wrote until it restarts.
    const SHARED: (usize, usize) = (16_384, 1 << 20);

    /// Word `n` of the disk, of its last part.
    const fn shared_word(n: usize) -> usize {
        first_word(SHARED.0 * (512 / 8) + n - DISK_SIZE / 8)
    }

    /// Word `n` of a disk of these two parts before the first run.
    const fn first_of((first, count, second): (usize, usize, usize), n: usize) -> usize {
        const WORDS: usize = 512 / 8;
        if n < count * WORDS {
            first_word(first * WORDS + n)
        } else {
            first_word((second - count) * WORDS + n)
        }
    }

    /// Word `n` of the real disk before the first run, which the bench wrote.
    const fn first_word(n: usize) -> usize {
        n.wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    /// The disk, and room for a piece of it.
    struct Disk<'a> {
        file: usize,
        /// How many processors take its interrupts in turn.
        processors: usize,
        piece: &'a mut [u8; PIECE],
    }

    impl Disk<'_> {
        /// Reads or writes the piece at an offset, and says how much of it was.
        fn pass(&mut self, call_number: usize, at: usize) -> isize {
            let piece = self.piece.as_mut_ptr().expose_provenance();
            call(call_number, [self.file, piece, PIECE, at, 0, 0])
        }

        /// Whether all that the guest may write holds this.
        fn holds(&mut self, word: fn(usize) -> usize) -> bool {
            self.holds_in(0..DISK_SIZE, word)
        }

        /// Whether these bytes of the disk hold this, read from the device and not from what Linux
        /// keeps of it.
        fn holds_in(&mut self, bytes: Range<usize>, word: fn(usize) -> usize) -> bool {
            const FORGET: usize = 0x1261;
            if call(CONTROL, [self.file, FORGET, 0, 0, 0, 0]) != 0 {
                return false;
            }
            bytes.step_by(PIECE).all(|at| {
                direct_disk(at / PIECE % self.processors)
                    && self.pass(READ_AT, at) == PIECE.cast_signed()
                    && (at / 8..)
                        .zip(self.piece.as_chunks().0)
                        .all(|(n, bytes)| usize::from_le_bytes(*bytes) == word(n))
            })
        }

        /// Fills all that the guest may write, and makes it last.
        fn fill(&mut self, word: fn(usize) -> usize) -> bool {
            self.fill_in(0..DISK_SIZE, word)
        }

        /// Fills these bytes of the disk, and makes them last.
        fn fill_in(&mut self, bytes: Range<usize>, word: fn(usize) -> usize) -> bool {
            bytes.step_by(PIECE).all(|at| {
                for (n, bytes) in (at / 8..).zip(self.piece.as_chunks_mut().0) {
                    *bytes = word(n).to_le_bytes();
                }
                self.pass(WRITE_AT, at) == PIECE.cast_signed()
            }) && call(SYNC, [self.file, 0, 0, 0, 0, 0]) == 0
        }

        /// Its second word.  The first is 0 before and after this program writes there.
        fn second_word(&mut self) -> usize {
            self.pass(READ_AT, 0);
            let [_, second, ..] = self.piece.as_chunks().0 else {
                return 0;
            };
            usize::from_le_bytes(*second)
        }

        /// Its size, as Linux has it.
        fn size(&self) -> usize {
            const SIZE: usize = 0x8008_1272;
            let mut size = 0_usize;
            let to = (&raw mut size).expose_provenance();
            call(CONTROL, [self.file, SIZE, to, 0, 0, 0]);
            size
        }
    }

    /// Has a processor take the disk's interrupts from now on.
    fn direct_disk(processor: usize) -> bool {
        let mut room = [0; 8192];
        let interrupt = number(interrupt_line(DISK, &mut room));
        let mut path = Log {
            line: [0; 160],
            used: 0,
        };
        let written = write!(path, "/proc/irq/{interrupt}/smp_affinity_list\0");
        let Ok(path) = CStr::from_bytes_until_nul(&path.line) else {
            return false;
        };
        let digit = u8::try_from(processor).map_or(b'?', |processor| b'0' + processor);
        written.is_ok() && write(path, &[digit])
    }

    /// Checks the disk, from this many processors.  The first run finds what it came with and writes
    /// other words, and the second finds them.
    fn check_disk(
        first_run: bool,
        (size, fresh, processors): (usize, bool, usize),
        came_with: fn(usize) -> usize,
        written: fn(usize) -> usize,
    ) {
        let mut room = [0; 64];
        let name = read(c"/sys/block/vda/serial", &mut room);
        check("the disk says its name", name == b"odo-bench-disk");
        // So that each piece is asked for by itself, and interrupts by itself.
        let alone = write(c"/sys/block/vda/queue/read_ahead_kb", b"0");
        check("Linux reads no further than it is asked", alone);
        let mut disk = Disk {
            file: open(c"/dev/vda", READ_AND_WRITE),
            processors,
            piece: &mut [0; PIECE],
        };
        check("the disk has its size", disk.size() == size);
        if first_run {
            check("the disk holds what it came with", disk.holds(came_with));
            check("it takes what is written", disk.fill(written));
        }
        check("the disk holds what was written", disk.holds(written));
        if size > DISK_SIZE {
            let shared = DISK_SIZE..size;
            let came_with = disk.holds_in(shared.clone(), shared_word);
            check(
                "a part that others start from too holds what it came with",
                came_with,
            );
            let filled = disk.fill_in(shared.clone(), written);
            if fresh {
                check("it takes changes", filled);
                check("it holds them", disk.holds_in(shared, written));
            } else {
                check("nobody can write there who only reads it", !filled);
                check("it holds what it did", disk.holds_in(shared, shared_word));
            }
        }
        call(CLOSE, [disk.file, 0, 0, 0, 0, 0]);
    }

    /// Whether an earlier life of this guest wrote this to its disk, which is all that a guest keeps.
    fn wrote_before(written: fn(usize) -> usize) -> bool {
        let mut disk = Disk {
            file: open(c"/dev/vda", READ_ONLY),
            processors: 1,
            piece: &mut [0; PIECE],
        };
        let second = disk.second_word();
        call(CLOSE, [disk.file, 0, 0, 0, 0, 0]);
        second == written(1)
    }

    /// Loads one of the distribution's drivers, which Linux unpacks by itself.
    fn load(path: &CStr) -> bool {
        const UNPACK: usize = 4;
        let file = open(path, READ_ONLY);
        let parameters = c"".as_ptr().expose_provenance();
        let done = call(LOAD, [file, parameters, UNPACK, 0, 0, 0]);
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
        done == 0
    }

    /// Asks a device for something, with a table that both read and write.
    fn control<T>(file: usize, request: usize, table: &mut T) -> bool {
        let at = (&raw mut *table).expose_provenance();
        call(CONTROL, [file, request, at, 0, 0, 0]) == 0
    }

    /// The low half of an address or a size, and the high one, as Linux's tables have them.
    fn halves(word: usize) -> [u32; 2] {
        [0, 32].map(|by| u32::try_from(word >> by & 0xffff_ffff).unwrap_or(0))
    }

    /// The two halves as one number.
    fn whole(halves: [u32; 2]) -> usize {
        let [low, high] = halves.map(|half| usize::try_from(half).unwrap_or(0));
        low | high << 32
    }

    /// The bytes of one way to drive a screen, in Linux's table of them: 17 words.
    const MODE: usize = 17;

    /// The screen, and the picture that this program has Linux show there.
    struct Picture {
        file: usize,
        drawing: Drawing,
        /// Linux's name for the memory that the picture is in.
        handle: u32,
        /// Its number for the picture.
        number: u32,
        pixels: &'static mut [u32],
    }

    impl Picture {
        /// Its width and its height, as Linux's tables have them.
        fn size(drawing: Drawing) -> [u32; 2] {
            [drawing.width, drawing.height].map(|size| u32::try_from(size).unwrap_or(0))
        }

        /// Has Linux make a picture that fills the screen, and draws the first one in it.
        fn new(drawing: Drawing) -> Option<Self> {
            const MAKE: usize = 0xc020_64b2;
            const PLACE: usize = 0xc010_64b3;
            const NAME: usize = 0xc01c_64ae;
            const SHARED: usize = 1;
            const READ_WRITE: usize = 3;
            let file = open(c"/dev/dri/card0", READ_AND_WRITE);
            let [width, height] = Self::size(drawing);
            // Its height, its width, the bits of a pixel, no flags; then what Linux says: its
            // handle, the bytes of a line, and its size.
            let mut made = [height, width, 32, 0, 0, 0, 0, 0];
            if !control(file, MAKE, &mut made) {
                return None;
            }
            let [_, _, _, _, handle, line, size @ ..] = made;
            let mut place = [handle, 0, 0, 0];
            // Its number, the size, the bytes of a line, the bits and the colored bits of a
            // pixel, and the handle.
            let mut named = [0, width, height, line, 32, 24, handle];
            if usize::try_from(line) != Ok(4 * drawing.width)
                || whole(size) < drawing.size()
                || !control(file, PLACE, &mut place)
                || !control(file, NAME, &mut named)
            {
                return None;
            }
            let [_, _, place @ ..] = place;
            let at = call(
                MMAP,
                [0, drawing.size(), READ_WRITE, SHARED, file, whole(place)],
            );
            let at = usize::try_from(at).ok().filter(|at| *at != 0)?;
            // SAFETY: Linux gave this program this memory, which holds a picture of that size.
            // Nothing else in this program uses it.
            let pixels = unsafe {
                core::slice::from_raw_parts_mut(
                    with_exposed_provenance_mut::<u32>(at),
                    drawing.width * drawing.height,
                )
            };
            for (n, place) in pixels.iter_mut().enumerate() {
                *place = drawing.pixel(n, false);
            }
            let [number, ..] = named;
            Some(Self {
                file,
                drawing,
                handle,
                number,
                pixels,
            })
        }

        /// Puts the picture on the screen, which must have its size.
        fn show(&self) -> bool {
            const PARTS: usize = 0xc040_64a0;
            const CONNECTOR: usize = 0xc050_64a7;
            const SHOW: usize = 0xc068_64a2;
            let (mut screen, mut connector) = (0_u32, 0_u32);
            let [screen_at, connector_at] =
                [&raw mut screen, &raw mut connector].map(|at| halves(at.expose_provenance()));
            // Where to put the numbers of the pictures, the screens, the connectors and the
            // encoders; how many there is room for; and the sizes of a picture.
            let mut parts = [[0; 2]; 8];
            parts[1] = screen_at;
            parts[2] = connector_at;
            parts[4] = [0, 1];
            parts[5] = [1, 0];
            if !control(self.file, PARTS, &mut parts) {
                return false;
            }
            let mut modes = [[0_u32; MODE]; 64];
            // Asked with room for no mode, Linux looks what the screen can do.
            for room in [0, 64] {
                let mut about = [0_u32; 20];
                [about[2], about[3]] = halves(modes.as_mut_ptr().expose_provenance());
                about[8] = room;
                about[12] = connector;
                if !control(self.file, CONNECTOR, &mut about) {
                    return false;
                }
            }
            // The second word of a mode begins with its width, and the fourth, in its upper
            // half, with its height.
            let [width, height] = Self::size(self.drawing);
            let Some(mode) = modes
                .iter()
                .find(|[_, across, _, down, ..]| across & 0xffff == width && down >> 16 == height)
            else {
                return false;
            };
            // One connector, the screen, the picture, from its corner on; then the mode.
            let mut shown = [0_u32; 26];
            let [low, high] = halves((&raw mut connector).expose_provenance());
            let (start, rest) = shown.split_at_mut(9);
            start.copy_from_slice(&[low, high, 1, screen, self.number, 0, 0, 0, 1]);
            rest.copy_from_slice(mode);
            control(self.file, SHOW, &mut shown)
        }

        /// Draws what the second picture changes, and has the driver copy that and no more.  When
        /// a program only says where it drew (`DIRTYFB`), this kernel copies the whole picture.
        fn change(&mut self) -> bool {
            const COPY: usize = 0xc02c_6447;
            let [left, top, right, bottom] = CHANGED;
            let width = self.drawing.width;
            for down in top..bottom {
                for n in down * width + left..down * width + right {
                    if let Some(place) = self.pixels.get_mut(n) {
                        *place = self.drawing.pixel(n, true);
                    }
                }
            }
            let part = [
                left,
                top,
                right - left,
                bottom - top,
                4 * (top * width + left),
            ];
            let [left, top, width, height, from] =
                part.map(|number| u32::try_from(number).unwrap_or(0));
            // The picture's handle, a box of depth 1, and where the box begins in its memory.
            let mut copied = [self.handle, left, top, 0, width, height, 1, 0, from, 0, 0];
            control(self.file, COPY, &mut copied)
        }
    }

    /// Something that a keyboard or a pointer said: its type, its code and its value.
    type Said = (u16, u16, i32);

    const END: Said = (0, 0, 0);

    /// What the guest is to hear of what somebody types: a key goes down and up, then Control and
    /// Alt go down, and up because the guest loses the focus.  Then it has the focus again, and
    /// hears another key and the same end.  It hears neither the digits that choose its window nor
    /// what is typed for anybody else.
    fn typed(drawing: Drawing) -> [Said; 22] {
        let [first, second] = drawing.letters();
        let mut typed = [END; 22];
        for (letter, visit) in [first, second].into_iter().zip(typed.chunks_mut(11)) {
            visit.copy_from_slice(&[
                (1, letter, 1),
                END,
                (1, letter, 0),
                END,
                (1, 29, 1),
                END,
                (1, 56, 1),
                END,
                (1, 29, 0),
                (1, 56, 0),
                END,
            ]);
        }
        typed
    }

    /// And of the pointer: a place, the left button, both wheels, and another place in the same
    /// line.
    fn pointed(drawing: Drawing) -> [Said; 13] {
        let [first, second] = POINTED;
        let across = |(column, _)| place(column, drawing.width).into();
        [
            (3, 0, across(first)),
            (3, 1, place(first.1, drawing.height).into()),
            END,
            (1, 0x110, 1),
            END,
            (1, 0x110, 0),
            END,
            (2, 8, -1),
            END,
            (2, 6, 2),
            END,
            (3, 0, across(second)),
            END,
        ]
    }

    /// The device of this name among the first two, open to be read without waiting.
    fn input_device(name: &[u8]) -> Option<usize> {
        const NAME: usize = 0x8020_4506;
        [c"/dev/input/event0", c"/dev/input/event1"]
            .into_iter()
            .map(|path| open(path, READ_WITHOUT_WAITING))
            .find(|file| {
                let mut room = [0_u8; 32];
                let at = room.as_mut_ptr().expose_provenance();
                call(CONTROL, [*file, NAME, at, 0, 0, 0]) > 0 && room.starts_with(name)
            })
    }

    /// Whether a device says exactly this.  A guest beside this one may take a while to start, and
    /// nobody types before both have.
    fn hears(file: usize, expected: &[Said]) -> bool {
        let mut expected = expected.iter();
        let mut next = expected.next();
        let begin = now();
        while now() - begin < 60_000 * MILLISECOND {
            // The time in two words, and then what was said.
            let mut event = [0_u64; 3];
            let at = event.as_mut_ptr().expose_provenance();
            if call(READ, [file, at, 24, 0, 0, 0]) != 24 {
                if next.is_none() {
                    return true;
                }
                sleep(MILLISECOND);
                continue;
            }
            let [_, _, said] = event;
            let [a, b, c, d, value @ ..] = said.to_le_bytes();
            let said = (
                u16::from_le_bytes([a, b]),
                u16::from_le_bytes([c, d]),
                i32::from_le_bytes(value),
            );
            if next != Some(&said) {
                say(format_args!("init: heard {said:?} and not {next:?}"));
                return false;
            }
            next = expected.next();
        }
        false
    }

    /// Checks the screen, the keyboard and the pointer.  The bench looks at the pictures, and it
    /// uses the keyboard and the pointer when it saw the first.
    fn check_desktop(drawing: Drawing) {
        let loaded = [
            c"/virtio_dma_buf.ko.zst",
            c"/virtio-gpu.ko.zst",
            c"/virtio_input.ko.zst",
        ]
        .into_iter()
        .all(load);
        check("Linux loads its own drivers", loaded);
        let keyboard = input_device(b"Odo keyboard\0");
        let pointer = input_device(b"Odo pointer\0");
        let (Some(keyboard), Some(pointer)) = (keyboard, pointer) else {
            fail(format_args!("no keyboard or no pointer"));
        };
        let Some(mut picture) = Picture::new(drawing) else {
            fail(format_args!("no picture"));
        };
        check("a picture is on the screen", picture.show());
        check(
            "the keyboard says what it is to say",
            hears(keyboard, &typed(drawing)),
        );
        check("so does the pointer", hears(pointer, &pointed(drawing)));
        check("a part of the picture changes", picture.change());
    }

    /// How many bytes go each way in a stream.
    const STREAM: usize = 1 << 20;

    /// The network, as one of two guests that run side by side has it.
    struct Network {
        /// It is the second of two.
        other: bool,
        /// A socket for frames of a kind that nothing else here uses.
        frames: usize,
    }

    impl Network {
        /// The kind.
        const KIND: u16 = 0x88b5;

        /// Gives the network device an address and turns it on.
        fn new(other: bool) -> Option<Self> {
            const SET_ADDRESS: usize = 0x8916;
            const SET_FLAGS: usize = 0x8914;
            const GET_NUMBER: usize = 0x8933;
            const UP: [u8; 2] = [1, 0];
            const PACKETS: usize = 17;
            const RAW: usize = 3;
            let number = if other { 2 } else { 1 };
            let datagrams = call(SOCKET, [2, 2, 0, 0, 0, 0]).cast_unsigned();
            let mut wanted = [0; 40];
            let (name, value) = wanted.split_at_mut(16);
            name.get_mut(..4)?.copy_from_slice(b"eth0");
            let value = value.first_chunk_mut::<16>()?;
            *value = Self::place(number, 0);
            if !control(datagrams, SET_ADDRESS, &mut wanted) {
                return None;
            }
            wanted.get_mut(16..18)?.copy_from_slice(&UP);
            if !control(datagrams, SET_FLAGS, &mut wanted)
                || !control(datagrams, GET_NUMBER, &mut wanted)
            {
                return None;
            }
            call(CLOSE, [datagrams, 0, 0, 0, 0, 0]);
            let device = *wanted.get(16..)?.first_chunk::<4>()?;
            let kind = Self::KIND.to_be();
            let how = RAW | READ_WITHOUT_WAITING;
            let frames = call(SOCKET, [PACKETS, how, kind.into(), 0, 0, 0]).cast_unsigned();
            // The family, the kind, the device, and no address.
            let mut from = [0_u8; 20];
            from.get_mut(..2)?.copy_from_slice(&17_u16.to_le_bytes());
            from.get_mut(2..4)?.copy_from_slice(&kind.to_le_bytes());
            from.get_mut(4..8)?.copy_from_slice(&device);
            let at = from.as_ptr().expose_provenance();
            let bound = call(BIND, [frames, at, from.len(), 0, 0, 0]) == 0;
            bound.then_some(Self { other, frames })
        }

        /// Where a guest listens, as Linux's calls have it: the family, a port and `10.0.0.x`.  The port
        /// is another one after the other guest was started again.
        const fn place(number: u8, port: u8) -> [u8; 16] {
            [
                2,
                0,
                0x1f,
                0x90 + port,
                10,
                0,
                0,
                number,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]
        }

        /// Sends frames under an address that is not its own, and then one under its own, until
        /// both guests have had one from the other.  Whether no false one came.
        fn frames_are_honest(&self, stream: usize) -> bool {
            const NOBODY: [u8; 6] = [2, 0x64, 0x6f, 0, 0, 9];
            let [own, peer] = if self.other {
                let [first, second] = ADDRESSES;
                [second, first]
            } else {
                ADDRESSES
            };
            let mut heard = false;
            let mut answered = false;
            let begin = now();
            while now() - begin < 60_000 * MILLISECOND {
                // As nobody, as the one that is to get it, and as itself.
                for (source, genuine) in [(NOBODY, 0), (peer, 0), (own, 1)] {
                    let mut frame = [0_u8; 60];
                    let start = [&peer[..], &source, &Self::KIND.to_be_bytes(), &[genuine]];
                    let mut places = frame.iter_mut();
                    for byte in start.into_iter().flatten() {
                        if let Some(place) = places.next() {
                            *place = *byte;
                        }
                    }
                    let at = frame.as_ptr().expose_provenance();
                    call(WRITE, [self.frames, at, frame.len(), 0, 0, 0]);
                }
                if answered {
                    return true;
                }
                let mut frame = [0_u8; 64];
                let at = frame.as_mut_ptr().expose_provenance();
                while call(READ, [self.frames, at, frame.len(), 0, 0, 0]) > 0 {
                    let from: Option<&[u8]> = frame.get(6..12);
                    if from != Some(&peer) || frame.get(14) != Some(&1) {
                        say(format_args!("init: a frame from {from:x?}"));
                        return false;
                    }
                    heard = true;
                }
                if heard {
                    // It says so, and waits until the other does.
                    let mut byte = [0_u8; 1];
                    let at = byte.as_mut_ptr().expose_provenance();
                    answered = call(WRITE, [stream, at, 1, 0, 0, 0]) == 1
                        && call(READ, [stream, at, 1, 0, 0, 0]) == 1;
                    if !answered {
                        return false;
                    }
                }
                sleep(10 * MILLISECOND);
            }
            false
        }
    }

    /// Word `n` of what one of the two sends.
    fn sent_word(other: bool, n: usize) -> usize {
        if other {
            first_word(n)
        } else {
            first_word(n).swap_bytes()
        }
    }

    /// Sends a whole stream.
    fn sends(stream: usize, other: bool) -> bool {
        let mut piece = [0_u8; PIECE];
        (0..STREAM).step_by(PIECE).all(|at| {
            for (n, bytes) in (at / 8..).zip(piece.as_chunks_mut().0) {
                *bytes = sent_word(other, n).to_le_bytes();
            }
            let mut rest = &piece[..];
            while !rest.is_empty() {
                let from = rest.as_ptr().expose_provenance();
                let sent = call(WRITE, [stream, from, rest.len(), 0, 0, 0]);
                match usize::try_from(sent).ok().and_then(|sent| rest.get(sent..)) {
                    Some(left) if sent > 0 => rest = left,
                    _ => return false,
                }
            }
            true
        })
    }

    /// Whether a whole stream comes as the other sent it.
    fn receives(stream: usize, other: bool) -> bool {
        let mut piece = [0_u8; PIECE];
        (0..STREAM).step_by(PIECE).all(|at| {
            let mut length = 0;
            while let Some(rest) = piece.get_mut(length..).filter(|rest| !rest.is_empty()) {
                let to = rest.as_mut_ptr().expose_provenance();
                let more = call(READ, [stream, to, rest.len(), 0, 0, 0]);
                match usize::try_from(more) {
                    Ok(more @ 1..) => length += more,
                    _ => return false,
                }
            }
            (at / 8..)
                .zip(piece.as_chunks().0)
                .all(|(n, bytes)| usize::from_le_bytes(*bytes) == sent_word(other, n))
        })
    }

    /// Tries to reach a place, whose first two bytes are its family.
    fn connect(place: [u8; 16]) -> (usize, isize) {
        let [family, ..] = place;
        let stream = call(SOCKET, [family.into(), 1, 0, 0, 0, 0]).cast_unsigned();
        let at = place.as_ptr().expose_provenance();
        (stream, call(CONNECT, [stream, at, place.len(), 0, 0, 0]))
    }

    /// A stream between the two: the first waits at its place for the second, which may come long
    /// after it.
    fn stream(other: bool, place: [u8; 16]) -> Option<usize> {
        if !other {
            let [family, ..] = place;
            let at = place.as_ptr().expose_provenance();
            let listener = call(SOCKET, [family.into(), 1, 0, 0, 0, 0]).cast_unsigned();
            let listens = call(BIND, [listener, at, place.len(), 0, 0, 0]) == 0
                && call(LISTEN, [listener, 1, 0, 0, 0, 0]) == 0;
            let stream = call(ACCEPT, [listener, 0, 0, 0, 0, 0]);
            return usize::try_from(stream).ok().filter(|_| listens);
        }
        let begin = now();
        while now() - begin < 60_000 * MILLISECOND {
            let (stream, done) = connect(place);
            if done == 0 {
                return Some(stream);
            }
            call(CLOSE, [stream, 0, 0, 0, 0, 0]);
            sleep(50 * MILLISECOND);
        }
        None
    }

    /// Whether a mebibyte goes each way: one way at a time, so that a stream that comes back cannot
    /// pass for the other's.
    fn passes(stream: usize, other: bool) -> bool {
        if other {
            receives(stream, false) && sends(stream, true)
        } else {
            sends(stream, false) && receives(stream, true)
        }
    }

    /// Checks the sockets between this guest and the other, and gives the stream between them.
    /// `again` says that the other was started again, or that this one was.
    fn check_sockets(other: bool, again: bool) -> usize {
        const NUMBER: usize = 0x7b9;
        const REFUSED: isize = -104;
        /// Where something listens: the family, a port, and the number of a guest.
        const fn place(guest: u8, port: u8) -> [u8; 16] {
            [
                40,
                0,
                0,
                0,
                0x90 + port,
                0x1f,
                0,
                0,
                guest,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            ]
        }
        if other || !again {
            let loaded = [
                c"/vsock.ko.zst",
                c"/vmw_vsock_virtio_transport_common.ko.zst",
                c"/vmw_vsock_virtio_transport.ko.zst",
            ]
            .into_iter()
            .all(load);
            check("Linux knows the sockets", loaded);
        }
        let file = open(c"/dev/vsock", READ_ONLY);
        let mut number = 0_u32;
        let said = control(file, NUMBER, &mut number);
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
        let expected = if other { 4 } else { 3 };
        check("they have the guest's number", said && number == expected);
        // The one that stands for the host, and a guest that is not there.  Were nothing to answer,
        // Linux would wait for two seconds.
        for nobody in [2, 9] {
            let begin = now();
            let (stream, done) = connect(place(nobody, 0));
            let took = now() - begin;
            call(CLOSE, [stream, 0, 0, 0, 0, 0]);
            check(
                "a connection to nobody is refused at once",
                done == REFUSED && took < 1000 * MILLISECOND,
            );
        }
        let Some(stream) = stream(other, place(3, again.into())) else {
            fail(format_args!("no socket of the other guest answers"));
        };
        check(
            "a mebibyte goes over a socket, and another comes",
            passes(stream, other),
        );
        stream
    }

    /// The other guest hangs, and is started again, while this one runs on.  It takes nothing more, so its
    /// stream is over after a while, which this one is told, and then it can be talked to as before.
    fn check_other_restarts(old: usize) {
        let begin = now();
        let mut cut = false;
        while !cut && now() - begin < 60_000 * MILLISECOND {
            let byte = [0_u8; 1];
            let at = byte.as_ptr().expose_provenance();
            cut = call(WRITE, [old, at, 1, 0, 0, 0]) < 0;
            // Often enough that the other's buffers are soon full, each with one byte.
            sleep(2 * MILLISECOND);
        }
        check("a stream to a guest that hangs ends", cut);
        let Some(stream) = stream(false, Network::place(1, 1)) else {
            fail(format_args!("the other guest does not come back"));
        };
        check(
            "the other guest comes back, and the network works",
            passes(stream, false),
        );
        check_sockets(false, true);
    }

    /// Checks the network between this guest and the other.  `again` says that this one was started
    /// again.
    fn check_network(other: bool, again: bool) {
        let mut room = [0; 32];
        let address = read(c"/sys/class/net/eth0/address", &mut room);
        let expected: &[u8] = if other {
            b"02:64:6f:00:00:02\n"
        } else {
            b"02:64:6f:00:00:01\n"
        };
        check("the network device has its address", address == expected);
        let longest = read(c"/sys/class/net/eth0/mtu", &mut room);
        check("and says how long a packet can be", longest == b"1500\n");
        let Some(network) = Network::new(other) else {
            fail(format_args!("no network"));
        };
        let Some(stream) = stream(other, Network::place(1, again.into())) else {
            fail(format_args!("the other guest does not answer"));
        };
        check(
            "a mebibyte goes to the other guest, and another comes",
            passes(stream, other),
        );
        if !again {
            let honest = network.frames_are_honest(stream);
            check("no frame comes under a false address", honest);
        }
    }

    /// How much goes over the console, and how much of it at once.
    const TEXT: usize = 1 << 15;
    const LINE: usize = 1 << 11;

    /// Whether whoever is at the console types back all that this program writes there, turned
    /// over, as the bench does.
    fn console_answers() -> bool {
        const SET_MODE: usize = 0x5402;
        const SIZE: usize = 0x5413;
        let file = open(c"/dev/hvc0", READ_AND_WRITE);
        // No byte means anything, none is shown again, and a read waits for one: the four words
        // that say how, the kind of line, and the characters.
        let mode = [0_u32, 0, 0x8b0, 0, 0, 1 << 24, 0, 0, 0];
        let set = |request, at: *const u8| {
            call(CONTROL, [file, request, at.expose_provenance(), 0, 0, 0]) == 0
        };
        if !set(SET_MODE, mode.as_ptr().cast()) {
            return false;
        }
        // Linux gives the console its size a moment after it is opened.
        let mut size = [0_u16; 4];
        let begin = now();
        while size == [0; 4] && now() - begin < 1000 * MILLISECOND {
            if !set(SIZE, size.as_mut_ptr().cast()) {
                return false;
            }
        }
        if size != [24, 80, 0, 0] {
            return false;
        }
        let byte = |n: usize| {
            let word = first_word(n / 8).to_le_bytes();
            word.get(n % 8).copied().unwrap_or(0)
        };
        let mut line = [0_u8; LINE];
        (0..TEXT).step_by(LINE).all(|at| {
            for (n, place) in (at..).zip(&mut line) {
                *place = byte(n);
            }
            goes_whole(WRITE, file, &mut line)
                && goes_whole(READ, file, &mut line)
                && (at..).zip(&line).all(|(n, back)| *back == !byte(n))
        })
    }

    /// Reads or writes all of this, however many calls it takes.
    fn goes_whole(number: usize, file: usize, bytes: &mut [u8]) -> bool {
        let mut done = 0;
        while let Some(rest) = bytes.get_mut(done..).filter(|rest| !rest.is_empty()) {
            let at = rest.as_mut_ptr().expose_provenance();
            match usize::try_from(call(number, [file, at, rest.len(), 0, 0, 0])) {
                Ok(more @ 1..) => done += more,
                _ => return false,
            }
        }
        true
    }

    /// Checks the device that gives random numbers.
    fn check_random() {
        const DRIVER: &CStr = c"/virtio-rng.ko.zst";
        /// What the guest may take at once, and then in a second.
        const AT_ONCE: usize = 4096;
        const PER_SECOND: u64 = 4096;
        check("Linux knows the source of random numbers", load(DRIVER));
        let file = open(c"/dev/hwrng", READ_ONLY);
        let mut bytes = [0_u8; 4 * AT_ONCE];
        let begin = now();
        let came = goes_whole(READ, file, &mut bytes);
        let took = now() - begin;
        call(CLOSE, [file, 0, 0, 0, 0, 0]);
        check("they come, however many it asks for", came);
        // Of these many, each value of a byte comes 64 times, give or take 8.
        let mut counts = [0_u32; 256];
        for byte in &bytes {
            if let Some(count) = counts.get_mut(usize::from(*byte)) {
                *count += 1;
            }
        }
        let even = counts.iter().all(|count| (16..160).contains(count));
        check("no value is much more frequent than others", even);
        // If this guest was held meanwhile, as many as at first came for the time that it did not count.
        let rest = u64::try_from(bytes.len() - 2 * AT_ONCE).unwrap_or(0);
        let least = rest * 1000 * MILLISECOND / PER_SECOND;
        check("and no faster than they may", took >= least * 9 / 10);
    }

    /// Whether this program gets the processor back from one that never gives it up.
    fn preempts() -> bool {
        let Some(child) = start(|| loop {
            core::hint::spin_loop();
        }) else {
            return false;
        };
        for _ in 0..5 {
            sleep(20 * MILLISECOND);
        }
        call(KILL, [child, SIGNAL_KILL, 0, 0, 0, 0]);
        // It did not end well.
        !ended_well(child)
    }

    /// Whether Linux was started with a word that it does not know itself.
    ///
    /// `stack` is the stack this program began with: the number of arguments, the arguments, a
    /// zero, and then the words of the form `name=value`, up to another zero.
    fn told(stack: *const usize, word: &CStr) -> bool {
        // SAFETY: Linux put the count there.
        let arguments = unsafe { stack.read() };
        // SAFETY: that many places and a zero come after it, and then at least one more.
        let mut place = unsafe { stack.add(arguments + 2) };
        loop {
            // SAFETY: every place up to the second zero is there, and this stops at that zero.
            let at = unsafe { place.read() };
            if at == 0 {
                return false;
            }
            // SAFETY: Linux ended each of these texts with a zero.
            if unsafe { CStr::from_ptr(with_exposed_provenance(at)) } == word {
                return true;
            }
            // SAFETY: this was not the second zero, so there is a next place.
            place = unsafe { place.add(1) };
        }
    }

    /// The names of the interrupts of the disk, of each processor's timer, and of a processor
    /// that another wakes.
    const DISK: &[u8] = b"virtio0";
    const TIMER: &[u8] = b"arch_timer";
    const WAKE: &[u8] = b"Function call interrupts";
    /// How often a byte goes around.
    const ROUNDS: usize = 1000;

    /// Checks memory, the clock and four processors with their timers.
    fn check_processors() {
        let mut room = [0; 4096];
        let processors = read(c"/proc/cpuinfo", &mut room)
            .split(|byte| *byte == b'\n')
            .filter(|line| line.starts_with(b"processor"))
            .count();
        check("it has four processors", processors == PROCESSORS);
        check("each has its own number", numbers_are_their_own());
        check("64 MiB of memory hold what is written", memory_holds());
        check("a processor goes off and on again", go_off_and_on());
        let before = interrupts(WAKE);
        check("a byte goes around the processors", pass_around(ROUNDS));
        let woken = took(WAKE, before, ROUNDS.try_into().unwrap_or(u64::MAX) / 2);
        check("their interrupts woke them", woken);

        let (begin, before) = (now(), interrupts(TIMER));
        let moved = (0..PROCESSORS).all(|processor| {
            pin(processor) && {
                (0..5).for_each(|_| sleep(20 * MILLISECOND));
                true
            }
        });
        check("this program moves to each processor", moved);
        let slept = now() - begin;
        check("a sleep is not cut short", slept >= 400 * MILLISECOND);
        check("nor far too long", slept < 5000 * MILLISECOND);
        check(
            "the timer of each processor ended it",
            took(TIMER, before, 5),
        );
        check("the timer ends a busy program's turn", preempts());
    }

    /// Makes Linux crash, and stay so, with a watchdog that it had petted until then.
    fn hang() -> ! {
        const DRIVER: &CStr = c"/sbsa_gwdt.ko.zst";
        /// Linux's request that says after how many seconds the watchdog is to bark for good.
        const TIME: usize = 0xc004_5706;
        const SECONDS: u32 = 2;
        /// Longer than a packet waits for a guest that takes none.
        const AT_LAST: u32 = 10;
        check("Linux knows the watchdog", load(DRIVER));
        let file = open(c"/dev/watchdog", WRITE_ONLY);
        let sets = |to| {
            let mut seconds = to;
            control(file, TIME, &mut seconds) && seconds == to
        };
        check("it takes a time", sets(SECONDS));
        let write = |file, byte: &CStr| {
            let at = byte.as_ptr().expose_provenance();
            call(WRITE, [file, at, 1, 0, 0, 0]) == 1
        };
        let begin = now();
        let mut petted = true;
        while now() - begin < 2 * u64::from(SECONDS) * 1000 * MILLISECOND {
            petted &= write(file, c"p");
            sleep(200 * MILLISECOND);
        }
        check("a guest that pets it goes on", petted);
        check("it takes another", sets(AT_LAST));
        say(format_args!("init: crashing"));
        // Its command line has it start again by itself when it crashes.
        let stays = write(open(c"/proc/sys/kernel/panic", WRITE_ONLY), c"0");
        check("it is to stay as it crashes", stays);
        write(open(c"/proc/sysrq-trigger", WRITE_ONLY), c"c");
        fail(format_args!("Linux did not crash"))
    }

    extern "C" fn main(stack: *const usize) -> ! {
        let devices = mount(c"devtmpfs", c"/dev");
        check("Linux made its devices", devices);
        check("this is its first program", call(GETPID, [0; 6]) == 1);
        check("it shows its processes", mount(c"proc", c"/proc"));
        check("it shows its devices", mount(c"sysfs", c"/sys"));
        let beside = [c"run=left", c"run=right"]
            .into_iter()
            .zip(BESIDE)
            .find(|(word, _)| told(stack, word));
        let mut first_run = told(stack, c"run=first");
        if let Some((_, drawing)) = beside {
            // Each writes other words, so that either would find what the other wrote.
            if drawing.other {
                let written = |n| first_word(n).swap_bytes();
                first_run = !wrote_before(written);
                check_disk(
                    first_run,
                    (DISK_SIZE + SHARED.1, true, 2),
                    |n| first_of(RIGHT, n),
                    written,
                );
            } else {
                check_disk(
                    true,
                    (DISK_SIZE + SHARED.1, false, 2),
                    |n| first_of(LEFT, n),
                    |n| !first_word(n),
                );
            }
            check_random();
            // Whoever is in front of the screen comes only once.
            let again = drawing.other && !first_run;
            if !again {
                check_desktop(drawing);
            }
            check_network(drawing.other, again);
            let stream = check_sockets(drawing.other, again);
            if !drawing.other {
                check_other_restarts(stream);
            }
        } else {
            check_processors();
            let before = interrupts(DISK);
            check_disk(first_run, (DISK_SIZE, false, PROCESSORS), first_word, |n| {
                !first_word(n)
            });
            check("each processor took its interrupts", took(DISK, before, 1));
            let answered = console_answers();
            check("what is typed at the console comes, all of it", answered);
            check_random();
            check_desktop(ALONE);
        }
        let end = if first_run {
            RESTART
        } else {
            check(
                "the command line says how to end",
                told(stack, c"run=second") || beside.is_some(),
            );
            POWER_OFF
        };
        say(format_args!("init: every check passed"));
        if first_run && beside.is_some() {
            hang();
        }
        let [first, second] = MAGIC;
        let refused = call(REBOOT, [first, second, end, 0, 0, 0]);
        fail(format_args!("no end: {refused}"))
    }
}
