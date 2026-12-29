// SPDX-License-Identifier: MIT
//! The guest that attacks everything it can reach.
//!
//! Requests made at random alone would hardly get past the first check.  So most are nearly right: a
//! device is started and asked as a driver would, and then something about that is wrong, or changes while
//! the device looks.  The second processor writes into the queues and the buffers all the time.
//!
//! It does not switch itself off, wait for an interrupt or let its watchdog run out, which would only end
//! the attack.

#![allow(unsafe_code)]

use core::arch::global_asm;
use core::fmt::Write;

use crate::driver::{
    areas, offered, peek, peek_half, poke, poke_half, starting, Device, ACKNOWLEDGE, AREAS,
    DEVICES, DISK, NETWORK, NOTIFY, OFFERED, OFFERED_HALF, PENDING, POOL, QUEUE, READY, SCREEN,
    SIZE, SOCKET, STATUS, TAKEN, TAKEN_HALF, TERMINAL, VARIABLES,
};
use crate::kernel::{
    call, load, store, Out, CLOCK, CONSOLE, DISTRIBUTOR, INTERFACE, PET, WATCHDOG, WATCHDOG_TIME,
};

// Where the second processor begins, with a stack of its own.
global_asm!(
    ".global hostile_second",
    "hostile_second:",
    "adrp x1, {stack}",
    "add x1, x1, :lo12:{stack}",
    "add x1, x1, #{size}",
    "mov sp, x1",
    "adrp x1, vectors",
    "add x1, x1, :lo12:vectors",
    "msr vbar_el1, x1",
    "isb",
    "bl {second}",
    "b .",
    stack = sym STACK,
    size = const STACK_SIZE,
    second = sym second,
);

const STACK_SIZE: usize = 0x4000;

/// The stack of the second processor.
#[repr(align(16))]
struct Stack(#[expect(dead_code, reason = "only its place is used")] [u8; STACK_SIZE]);

static mut STACK: Stack = Stack([0; STACK_SIZE]);

unsafe extern "C" {
    safe static hostile_second: u8;
}

/// Power functions: the ones that only the attack's own second processor may call are not among them.
const FUNCTIONS: [u64; 12] = [
    0x8400_0000,
    0x8400_0003,
    0xc400_0003,
    0x8400_0004,
    0xc400_0004,
    0x8400_0006,
    0x8400_000a,
    0x8000_0000,
    0x8000_0001,
    0x8400_0005,
    0xc600_0001,
    0x8400_0010,
];
const START_PROCESSOR: u64 = 0xc400_0003;
const STOP_PROCESSOR: u64 = 0x8400_0002;
/// Those that would end the attack: a processor's sleep and end, and the machine's end.
const LAST: [u64; 6] = [
    0x8400_0001,
    0xc400_0001,
    STOP_PROCESSOR,
    0x8400_0008,
    0x8400_0009,
    0xc400_0012,
];

/// The watchdog's interrupt.
const WARNING: u64 = 41;

/// Every register of a device.
const REGISTERS: [u64; 24] = [
    0,
    4,
    8,
    0xc,
    OFFERED,
    OFFERED_HALF,
    TAKEN,
    TAKEN_HALF,
    QUEUE,
    0x34,
    SIZE,
    READY,
    NOTIFY,
    PENDING,
    ACKNOWLEDGE,
    STATUS,
    0x80,
    0x84,
    0x90,
    0x94,
    0xa0,
    0xa4,
    0xb0,
    0xfc,
];

/// Where nothing is, or no device: before, between and after what the guest has.
const NOWHERE: [u64; 10] = [
    0,
    0x07ff_fff8,
    0x0902_f000,
    0x0a00_8000,
    0x0a00_f000,
    0x0a02_0000,
    0x3fff_fff8,
    0x6000_0000,
    0x8000_0000,
    0xff_ffff_f000,
];

/// Numbers that look random, and are the same for the same seed.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mixed = (mixed ^ mixed >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ mixed >> 31
    }

    /// One below `bound`, or 0.
    fn below(&mut self, bound: u64) -> u64 {
        self.next().checked_rem(bound).unwrap_or(0)
    }

    /// True one time in `times`.
    fn once_in(&mut self, times: u64) -> bool {
        self.below(times) == 0
    }

    fn pick<T: Copy + Default>(&mut self, from: &[T]) -> T {
        let place = usize::try_from(self.next()).unwrap_or(0);
        let place = place.checked_rem(from.len()).unwrap_or(0);
        from.get(place).copied().unwrap_or_default()
    }

    /// A number at the edge of something, or any.
    fn edge(&mut self) -> u64 {
        const EDGES: [u64; 14] = [
            0,
            1,
            2,
            3,
            0x7f,
            0xff,
            0x7fff,
            0xffff,
            0x7fff_ffff,
            0xffff_ffff,
            0x1_0000_0000,
            0x7fff_ffff_ffff_ffff,
            0xffff_ffff_ffff_f000,
            0xffff_ffff_ffff_ffff,
        ];
        if self.once_in(3) {
            self.next()
        } else {
            self.pick(&EDGES)
        }
    }
}

/// Two numbers of 32 bits in one word.
const fn pair(low: u64, high: u64) -> u64 {
    low & 0xffff_ffff | high << 32
}

/// The low half of a number.
fn low(value: u64) -> u32 {
    u32::try_from(value & 0xffff_ffff).unwrap_or(0)
}

/// Its low 16 bits.
fn half(value: u64) -> u16 {
    u16::try_from(value & 0xffff).unwrap_or(0)
}

/// A buffer of a request: where in the pool, how long, and whether the device writes it.
#[derive(Clone, Copy, Default)]
struct Piece {
    at: u64,
    length: u64,
    writable: bool,
}

/// The most buffers of a request.
const PIECES: usize = 64;

/// A request that is being made.
struct Pieces {
    list: [Piece; PIECES],
    count: usize,
}

impl Pieces {
    fn new() -> Self {
        Self {
            list: [Piece::default(); PIECES],
            count: 0,
        }
    }

    fn add(&mut self, at: u64, length: u64, writable: bool) {
        if let Some(place) = self.list.get_mut(self.count) {
            *place = Piece {
                at,
                length,
                writable,
            };
            self.count += 1;
        }
    }

    fn all(&self) -> &[Piece] {
        self.list.get(..self.count).unwrap_or_default()
    }
}

/// What the attacker knows of a device that it started.
#[derive(Clone, Copy, Default)]
struct Started {
    size: u64,
    /// How many chains it published in each queue.
    published: [u16; 3],
}

/// The attack of the first processor.
struct Attack {
    random: Random,
    started: [Started; DEVICES.len()],
    /// An interrupt that it has taken and is not done with.
    kept: Option<u32>,
}

/// Attacks, in so many steps.
pub(crate) fn run(seed: u64, steps: u64) {
    let _ = writeln!(Out, "attacker: seed {seed}, {steps} steps");
    let mut attack = Attack {
        random: Random(seed),
        started: [Started::default(); DEVICES.len()],
        kept: None,
    };
    for _ in 0..steps {
        attack.step();
    }
    let _ = writeln!(Out, "attacker: done");
}

impl Attack {
    fn step(&mut self) {
        match self.random.below(100) {
            0..48 => self.ask(),
            48..54 => self.draw(),
            54..58 => self.interrupt(),
            58..60 => self.watch(),
            60..64 => self.start_device(),
            64..75 => self.touch_registers(),
            75..78 => self.be_answered(),
            78..82 => self.touch_other_devices(),
            82..86 => self.reach_nowhere(),
            86..90 => self.call(),
            90..94 => trapped(&mut self.random),
            94..96 => {
                run!("smc #0", in("x0") self.random.pick(&FUNCTIONS), lateout("x0") _);
            }
            _ => self.start_processor(),
        }
    }

    fn device(&mut self) -> (usize, &'static Device) {
        let number = usize::try_from(self.random.below(9)).unwrap_or(0);
        (number, DEVICES.get(number).unwrap_or(&DEVICES[DISK]))
    }

    /// Starts a device again, with something wrong about it now and then.
    fn start_device(&mut self) {
        let (number, _) = self.device();
        self.start(number);
    }

    fn start(&mut self, number: usize) {
        let Some(device) = DEVICES.get(number) else {
            return;
        };
        let random = &mut self.random;
        let size = if random.once_in(12) {
            low(random.edge())
        } else {
            random.pick(&[1, 2, 4, 8, 16, 32, 64, 64, 64])
        };
        // Every feature that it offers, or all but a few.
        let mut features = offered(device);
        if random.once_in(3) {
            features &= !(1 << 29);
        }
        if random.once_in(12) {
            features ^= 1 << random.below(64);
        }
        for queue in 0..device.queues {
            for area in areas(device.pool, queue.into()) {
                for word in 0..0x1000 / 8 {
                    poke(area + 8 * word, 0);
                }
            }
        }
        let wrong = random.once_in(3);
        starting(device, size, features, |register, value| {
            let mut value = value;
            if wrong && random.once_in(12) {
                match random.below(4) {
                    0 => return,
                    1 => value = low(random.edge()),
                    2 => value ^= 1 << random.below(32),
                    _ => store(device.registers + register, value),
                }
            }
            store(device.registers + register, value);
        });
        if let Some(started) = self.started.get_mut(number) {
            *started = Started {
                size: size.into(),
                published: [0; 3],
            };
        }
    }

    /// Asks a device for something, as it should be or nearly so.
    fn ask(&mut self) {
        let (number, device) = self.device();
        if load(device.registers + STATUS) != 15 {
            self.start(number);
        }
        // More of those that depend on much to be of use.
        let more = [DISK, VARIABLES, NETWORK, SOCKET].contains(&number);
        for _ in 0..if more { 4 } else { 1 } {
            let queue = self.random.below(device.queues.into());
            let pieces = self.request(number, device, queue);
            self.submit(number, device, queue, &pieces);
        }
    }

    /// Makes a picture, gives it memory, and draws and shows parts of it, or nearly so.
    fn draw(&mut self) {
        let device = &DEVICES[SCREEN];
        if load(device.registers + STATUS) != 15 {
            self.start(SCREEN);
        }
        let picture = 1 + self.random.below(5);
        let pixels = device.pool + 0x2_0000;
        for (n, kind) in [0x100, 0x101, 0x106, 0x105, 0x103, 0x105, 0x104, 0x102]
            .into_iter()
            .enumerate()
        {
            let random = &mut self.random;
            // It keeps some of them for later.
            if kind == 0x102 && !random.once_in(3) {
                break;
            }
            let head = 0x1_0000 + 0x1000 * u64::try_from(n).unwrap_or(0);
            let [x, y, width, height] = [(); 4].map(|()| 1 + random.below(32));
            let part = [pair(x, y), pair(width, height)];
            let words = match kind {
                0x101 => [pair(picture, 2), pair(64, 64), 0, 0, 0],
                0x106 => [pair(picture, 2), pixels, 0x2000, pixels + 0x2000, 0x2000],
                0x105 => [part[0], part[1], 4 * (64 * y + x), picture, 0],
                0x103 => [part[0], part[1], pair(0, picture), 0, 0],
                0x104 => [part[0], part[1], picture, 0, 0],
                _ => [picture, 0, 0, 0, 0],
            };
            let header = [kind, 0, 0];
            for (n, word) in (0..).zip(header.into_iter().chain(words)) {
                poke(device.pool + head + 8 * n, word);
            }
            let mut pieces = Pieces::new();
            pieces.add(head, 0x40, false);
            pieces.add(head + 0x800, 408, true);
            self.submit(SCREEN, device, 0, &pieces);
        }
    }

    /// Sends packets that nobody takes, and gives no more room than their answers need.
    fn be_answered(&mut self) {
        let device = &DEVICES[SOCKET];
        // Nothing waits in its queues then.
        self.start(SOCKET);
        for n in 0..4 {
            // From this guest to one that is not there: the start of a connection.
            let head = 0x1_0000 + 0x1000 * n;
            let at = device.pool + head;
            for (word, value) in
                (0..).zip([3, 5, 1 | 1 << 32, 1 << 32 | 1 << 48, 0x1_0000 << 32, 0])
            {
                poke(at + 8 * word, value);
            }
            let mut packet = Pieces::new();
            packet.add(head, 44, false);
            self.submit(SOCKET, device, 1, &packet);
            let mut room = Pieces::new();
            room.add(head + 0x800, 44, true);
            self.submit(SOCKET, device, 0, &room);
        }
    }

    /// Puts these buffers in a queue, with something wrong about them now and then.
    fn submit(&mut self, number: usize, device: &Device, queue: u64, pieces: &Pieces) {
        let Some(&Started { size, published }) = self.started.get(number) else {
            return;
        };
        let place = usize::try_from(queue).unwrap_or(0);
        let Some(&index) = published.get(place) else {
            return;
        };
        if !(1..=256).contains(&size) {
            return;
        }
        let random = &mut self.random;
        let [descriptors, available, _] = areas(device.pool, queue);
        let first = random.below(size);
        let last = pieces.all().len().saturating_sub(1);
        // About as often for a long request as for a short one.
        let odds = 24.max(4 * u64::try_from(last).unwrap_or(0));
        for (n, piece) in (0..).zip(pieces.all()) {
            let entry = descriptors + 16 * ((first + n) % size);
            let mut address = device.pool + piece.at;
            let mut length = piece.length;
            let goes_on = usize::try_from(n).is_ok_and(|n| n < last);
            let mut flags = u64::from(goes_on) | u64::from(piece.writable) << 1;
            let mut next = (first + n + 1) % size;
            if random.once_in(odds) {
                match random.below(6) {
                    0 => address = random.edge(),
                    // The first and the last bytes of the pool, and those beside it.
                    1 => address = device.pool + 0x20_0000 * random.below(5) - random.below(16),
                    2 => length = random.edge(),
                    3 => length = random.pick(&[0, 1, 11, 15, 43, 511, 513, 0x1_0000]),
                    4 => flags ^= 1 << random.below(4),
                    _ => next = random.edge(),
                }
            }
            poke(entry, address);
            poke(
                entry + 8,
                length & 0xffff_ffff | (flags & 0xffff) << 32 | (next & 0xffff) << 48,
            );
        }
        let head = if random.once_in(60) {
            random.edge()
        } else {
            first
        };
        poke_half(available + 4 + 2 * (u64::from(index) % size), half(head));
        let index = index.wrapping_add(if random.once_in(60) {
            half(random.edge())
        } else {
            1
        });
        // Whether, and when, it wants to be told.
        if random.once_in(4) {
            poke_half(available, half(random.below(2)));
            poke_half(available + 4 + 2 * size, half(random.next()));
        }
        poke_half(available + 2, index);
        if let Some(published) = self
            .started
            .get_mut(number)
            .and_then(|started| started.published.get_mut(place))
        {
            *published = index;
        }
        // Now and then several at once.
        if !random.once_in(4) {
            store(device.registers + NOTIFY, low(queue));
        }
        if random.once_in(4) {
            store(
                device.registers + ACKNOWLEDGE,
                load(device.registers + PENDING),
            );
        }
    }

    /// The buffers of a request to a device, with something in them that it knows.
    fn request(&mut self, number: usize, device: &Device, queue: u64) -> Pieces {
        let size = self.started.get(number).map_or(0, |started| started.size);
        let random = &mut self.random;
        let mut pieces = Pieces::new();
        // A page for what a request begins with, and then more for its data.
        let head = 0x1_0000 + 0x1000 * random.below(16);
        let data = 0x2_0000 + 0x200 * random.below(0x600);
        let at = device.pool + head;
        match number {
            DISK | VARIABLES => {
                let kind = random.pick(&[0, 0, 0, 1, 1, 1, 4, 8, 3]);
                let sectors = u64::from(load(device.registers + 0x100));
                let sector = if random.once_in(16) {
                    random.edge()
                } else if random.once_in(2) {
                    // A few that it comes back to: its own, and those that go elsewhere when it writes them.
                    random.pick(&[0, 3072]) + random.below(8)
                } else {
                    random.below(sectors + 2)
                };
                poke(at, kind);
                poke(at + 8, sector);
                pieces.add(head, 16, false);
                if kind == 8 {
                    pieces.add(data, 20, true);
                } else if kind != 4 && size == 64 && random.once_in(3) {
                    // As much as a request may ask for, or a sector more, in the same memory each time.
                    let more = random.below(2);
                    poke(at + 8, random.below(8));
                    for n in 0..62 {
                        let length = 0x1_0000 + if n == 0 { 512 * more } else { 0 };
                        pieces.add(0x4_0000, length, kind != 1);
                    }
                } else if kind != 4 {
                    for n in 0..random.below(4) {
                        let at = data + 0x2000 * n;
                        poke(device.pool + at, random.next());
                        pieces.add(at, 512 * random.below(9), kind != 1);
                    }
                }
                pieces.add(head + 0x100, 1, true);
            }
            NETWORK if queue == 1 => {
                poke(at, 0);
                // To the guest beside this one, to everybody or to nobody, from this one or not.
                let to = random.pick(&[0x0200_006f_6402, 0xffff_ffff_ffff, 0x0100_006f_6402]);
                let from = random.pick(&[0x0100_006f_6402, 0x0100_006f_6402, 0x0200_006f_6402]);
                for (n, byte) in (12..).zip(frame(to, from)) {
                    run!("strb {:w}, [{}]", in(reg) byte, in(reg) at + n);
                }
                pieces.add(head, 12, false);
                pieces.add(head + 12, 14 + random.below(1510), false);
            }
            // Room for an answer, and for no data.
            SOCKET if queue == 0 && random.once_in(12) => pieces.add(data, 44, true),
            SOCKET if queue == 1 => {
                let length = random.pick(&[0, 1, 100, 5000]);
                // From this guest or not, to itself, the one beside it, the host or nobody.
                poke(at, random.pick(&[3, 3, 3, 3, 4]));
                poke(at + 8, random.pick(&[4, 4, 4, 3, 2, 5]));
                poke(at + 16, random.below(4) | random.below(4) << 32);
                poke(
                    at + 24,
                    length | 1 << 32 | random.pick(&[1, 2, 3, 4, 5, 5, 5, 6, 7, 9]) << 48,
                );
                poke(at + 32, random.below(4) | 0x1_0000 << 32);
                poke(at + 40, 0);
                pieces.add(head, 44, false);
                if length != 0 {
                    pieces.add(data, length, false);
                }
            }
            SCREEN => {
                let words = drawing(random, device.pool + data);
                for (n, word) in (0..).zip(words) {
                    poke(at + 8 * n, word);
                }
                pieces.add(head, 0x100, false);
                pieces.add(head + 0x800, 24 + random.below(400), true);
            }
            TERMINAL => pieces.add(data, random.below(600), queue == 0),
            _ => {
                for n in 0..=random.below(3) {
                    let length = 8 + random.below(2000);
                    pieces.add(data + 0x1000 * n, length, queue != 1);
                }
            }
        }
        pieces
    }

    /// Reads or writes a device's registers in any way.
    fn touch_registers(&mut self) {
        let (_, device) = self.device();
        let random = &mut self.random;
        for _ in 0..random.below(8) {
            let offset = if random.once_in(3) {
                random.below(0x1000)
            } else {
                random.pick(&REGISTERS)
            };
            let value = match offset {
                QUEUE | NOTIFY => random.below(4),
                READY | TAKEN_HALF | OFFERED_HALF => random.below(3),
                STATUS => random.pick(&[0, 1, 3, 11, 15, 128, 143, 64]),
                _ if AREAS.contains(&offset) => device.pool + random.below(POOL),
                _ => random.edge(),
            };
            let how = if random.once_in(3) { random.next() } else { 2 };
            access(device.registers + offset, value, how, random.once_in(2));
        }
    }

    /// The same for the devices that are no virtio devices.
    fn touch_other_devices(&mut self) {
        let random = &mut self.random;
        let base = random.pick(&[DISTRIBUTOR, CONSOLE, CLOCK, WATCHDOG, WATCHDOG + 0x1000]);
        for _ in 0..random.below(8) {
            let most = random.pick(&[0x10, 0x100, 0x100, 0x1000]);
            let offset = random.below(most);
            let write = random.once_in(2);
            // The first register of the watchdog starts it, and the console prints what it is given.
            if write && offset < 8 && [WATCHDOG, CONSOLE].contains(&base) {
                continue;
            }
            access(base + offset, random.edge(), random.next(), write);
        }
    }

    /// Asks for interrupts in ways that make sense, and takes some of them.
    fn interrupt(&mut self) {
        let random = &mut self.random;
        // Most of them on, with a few priorities, for one of the processors or both.
        store(DISTRIBUTOR, u32::from(!random.once_in(12)));
        for (offset, last) in [
            (0x100, 0x104),
            (0x180, 0x184),
            (0x200, 0x204),
            (0x280, 0x284),
        ] {
            if random.once_in(3) {
                let some = random.next() & random.next();
                store(DISTRIBUTOR + random.pick(&[offset, last]), low(some));
            }
        }
        for _ in 0..random.below(6) {
            let interrupt = random.below(64);
            let priority = random.pick(&[0, 8, 0x40, 0x80, 0xa0, 0xf8, 0xff]);
            access(DISTRIBUTOR + 0x400 + interrupt, priority, 0, true);
            let targets = random.pick(&[1, 1, 2, 3, 0, 0xff]);
            access(DISTRIBUTOR + 0x800 + interrupt, targets, 0, true);
        }
        if random.once_in(4) {
            store(DISTRIBUTOR + 0xc08, low(random.next()));
        }
        // To one of them, to the other, or to itself.
        for _ in 0..random.below(4) {
            let to = random.pick(&[1 << 16, 2 << 16, 3 << 16, 1 << 24, 2 << 24]);
            store(DISTRIBUTOR + 0xf00, low(to | random.below(16)));
        }
        // Its physical timer, soon.
        if random.once_in(3) {
            run!("msr cntp_tval_el0, {}", in(reg) random.below(0x2_0000));
            run!("msr cntp_ctl_el0, {}", in(reg) 1_u64);
        }
        take_interrupts(random, &mut self.kept);
    }

    /// Switches the watchdog on, lets it warn now and then, and switches it off.  Sets the clock too.
    fn watch(&mut self) {
        let random = &mut self.random;
        // So long that it does not run out.
        let long = 0x7000_0000 | random.next();
        store(WATCHDOG_TIME, low(long));
        // So that its interrupt goes to this processor, and nothing is more urgent.
        if random.once_in(2) {
            access(DISTRIBUTOR + 0x400 + WARNING, 0, 0, true);
            access(DISTRIBUTOR + 0x800 + WARNING, 1, 0, true);
            store(DISTRIBUTOR + 0x104, 1 << (WARNING - 32));
            store(DISTRIBUTOR, 1);
        }
        store(WATCHDOG, 1);
        for _ in 0..random.below(4) {
            match random.below(5) {
                0 => store(PET, low(random.next())),
                1 => {
                    // Its time is over now, for the first time.
                    store(PET, 0);
                    let now = low(read!("cntvct_el0"));
                    if now > 0x1000 {
                        store(WATCHDOG + 0x10, now - 0x1000);
                    }
                }
                _ => drop(load(
                    WATCHDOG + random.pick(&[0, 8, 0x10, 0x14, 0xfcc, 0x1000, 0x1fcc]),
                )),
            }
        }
        store(WATCHDOG, 0);
        if random.once_in(2) {
            store(CLOCK + 8, low(random.next()));
        }
    }

    /// Reads, writes or runs what is not there.
    fn reach_nowhere(&mut self) {
        let random = &mut self.random;
        let address = random.pick(&NOWHERE);
        if random.once_in(4) {
            run!("blr {}", in(reg) address, out("x30") _);
        } else {
            access(address, random.next(), random.next(), random.once_in(2));
        }
    }

    fn call(&mut self) {
        let random = &mut self.random;
        let mut function = if random.once_in(4) {
            0x8400_0000 | random.next() & 0x4000_001f
        } else {
            random.pick(&FUNCTIONS)
        };
        if LAST.contains(&function) {
            function ^= 0x100;
        }
        let target = random.pick(&[0, 1, 1, 2, 256, u64::MAX, 0x1_0000_0001]);
        // Where a processor cannot begin, unless it is where it is to.
        let entry = random.pick(&[second_entry(), 0x4220_0002, 0x0a00_0000, 0x7000_0000, 0]);
        call(function, target, entry, random.next());
    }

    /// Lets the second processor begin again, if it has stopped.
    fn start_processor(&mut self) {
        call(START_PROCESSOR, 1, second_entry(), self.random.next());
    }
}

fn second_entry() -> u64 {
    let entry = (&raw const hostile_second).expose_provenance();
    u64::try_from(entry).unwrap_or(0)
}

/// The first 14 bytes of a frame.
fn frame(to: u64, from: u64) -> [u8; 14] {
    let mut bytes = [0; 14];
    let numbers = [to, from].map(u64::to_le_bytes);
    let addresses = numbers.iter().flat_map(|number| number.iter().take(6));
    for (byte, from) in bytes.iter_mut().zip(addresses) {
        *byte = *from;
    }
    bytes
}

/// A request to the screen, of a few pictures: 24 bytes of header, and then its numbers.
fn drawing(random: &mut Random, pixels: u64) -> [u64; 8] {
    let picture = random.below(5);
    let [width, height] = [(); 2].map(|()| 1 + random.below(64));
    let [x, y] = [(); 2].map(|()| random.pick(&[0, 0, 0, 1, 63, 0xffff_ffff]));
    let part = [pair(x, y), pair(width, height)];
    let kind = random.pick(&[
        0x100, 0x101, 0x101, 0x102, 0x103, 0x104, 0x105, 0x105, 0x106, 0x106, 0x107, 0x300, 0x301,
        0x108,
    ]);
    let [first, second, third, fourth, fifth] = match kind {
        0x101 => [pair(picture, 1 + random.below(3)), pair(64, 64), 0, 0, 0],
        0x103 => [part[0], part[1], pair(random.below(8) / 7, picture), 0, 0],
        0x104 => [part[0], part[1], picture, 0, 0],
        0x105 => [
            part[0],
            part[1],
            random.below(2) * 4 * (64 * y + x),
            picture,
            0,
        ],
        // Its memory in two pieces.
        0x106 => {
            let pieces = random.pick(&[1, 2, 2, 3, 0xffff_ffff]);
            [
                pair(picture, pieces),
                pixels,
                0x2000,
                pixels + 0x2000,
                0x2000,
            ]
        }
        0x300 | 0x301 => [pair(0, x), pair(y, 0), pair(picture, 0), 0, 0],
        _ => [picture, 0, 0, 0, 0],
    };
    let fence = random.below(2);
    [
        pair(kind, fence),
        random.next(),
        0,
        first,
        second,
        third,
        fourth,
        fifth,
    ]
}

/// Loads or stores, in one of the ways that there are.
fn access(address: u64, value: u64, how: u64, write: bool) {
    // Without an MMU, one that is not aligned never leaves the guest.
    let [half, word, double] = [1, 3, 7].map(|rest| address & !rest);
    match (write, how % 12) {
        (true, 0) => run!("strb {:w}, [{}]", in(reg) value, in(reg) address),
        (true, 1) => run!("strh {:w}, [{}]", in(reg) value, in(reg) half),
        (true, 2..7) => run!("str {:w}, [{}]", in(reg) value, in(reg) word),
        (true, 7) => run!("stp {:w}, {:w}, [{}]", in(reg) value, in(reg) value, in(reg) word),
        (true, 8) => run!("stlr {:w}, [{}]", in(reg) value, in(reg) word),
        (true, 9) => run!("dc ivac, {}", in(reg) address),
        (true, _) => run!("str {}, [{}]", in(reg) value, in(reg) double),
        (false, 0) => run!("ldrb {:w}, [{}]", out(reg) _, in(reg) address),
        (false, 1) => run!("ldrh {:w}, [{}]", out(reg) _, in(reg) half),
        (false, 2..5) => run!("ldr {:w}, [{}]", out(reg) _, in(reg) word),
        (false, 5) => run!("ldrsb {:w}, [{}]", out(reg) _, in(reg) address),
        (false, 6) => run!("ldrsb {}, [{}]", out(reg) _, in(reg) address),
        (false, 7) => run!("ldrsh {}, [{}]", out(reg) _, in(reg) half),
        (false, 8) => run!("ldrsw {}, [{}]", out(reg) _, in(reg) word),
        (false, 9) => run!("ldp {}, {}, [{}]", out(reg) _, out(reg) _, in(reg) double),
        (false, 10) => run!("ldar {:w}, [{}]", out(reg) _, in(reg) word),
        (false, _) => run!("ldr {}, [{}]", out(reg) _, in(reg) double),
    }
}

/// Takes interrupts of those that wait, without being interrupted, and does not always say that it is
/// done with one: one is `kept` for later.
fn take_interrupts(random: &mut Random, kept: &mut Option<u32>) {
    store(INTERFACE + 4, 0xff);
    store(INTERFACE, 1);
    for _ in 0..random.below(6) {
        if random.once_in(3) {
            if let Some(taken) = kept.take() {
                store(INTERFACE + 0x10, taken);
            }
        }
        let taken = load(INTERFACE + 0xc);
        if taken & 0x3ff >= 1020 {
            break;
        }
        if kept.is_none() && random.once_in(4) {
            *kept = Some(taken);
        } else {
            store(INTERFACE + 0x10, taken);
        }
    }
}

/// Uses a system register or an instruction that is not the guest's own to use.
fn trapped(random: &mut Random) {
    let value = random.edge();
    match random.below(18) {
        0 => drop(read!("id_aa64pfr0_el1")),
        1 => drop(read!("id_aa64dfr0_el1")),
        2 => drop(read!("id_aa64mmfr0_el1")),
        3 => drop(read!("id_aa64isar1_el1")),
        4 => drop(read!("s3_0_c0_c7_7")),
        5 => drop(read!("cntpct_el0")),
        6 => drop(read!("cntp_ctl_el0")),
        7 => drop(read!("cntp_tval_el0")),
        8 => drop(read!("cntp_cval_el0")),
        9 => run!("msr cntp_ctl_el0, {}", in(reg) value),
        10 => run!("msr cntp_tval_el0, {}", in(reg) value),
        11 => run!("msr cntp_cval_el0, {}", in(reg) value),
        12 => run!("msr mdscr_el1, {}", in(reg) value),
        13 => run!("msr pmcr_el0, {}", in(reg) value),
        14 => drop(read!("actlr_el1")),
        15 => run!("dc isw, {}", in(reg) value),
        16 => run!("msr oslar_el1, {}", in(reg) value),
        _ => run!("brk #1"),
    }
}

/// The attack of the second processor: it changes what the devices look at while they look, and then
/// stops.
extern "C" fn second(seed: u64) -> ! {
    let mut random = Random(seed);
    let mut kept = None;
    for _ in 0..200 + random.below(2000) {
        let number = usize::try_from(random.below(9)).unwrap_or(0);
        let device = DEVICES.get(number).unwrap_or(&DEVICES[SCREEN]);
        let [descriptors, available, used] = areas(device.pool, random.below(device.queues.into()));
        match random.below(16) {
            // One bit of a descriptor, of the first few places of a ring, or of what a request
            // begins with.
            0..3 => flip(&mut random, descriptors, 0x100),
            3 => flip(&mut random, device.pool + 0x2_0000, 0x4000),
            5 => flip(&mut random, available, 0x10),
            6 => flip(&mut random, used, 0x20),
            4 | 7..12 => {
                let page = device.pool + 0x1_0000 + 0x1000 * random.below(16);
                flip(&mut random, page, 0x40);
            }
            12 => {
                let index = peek_half(available + 2);
                poke_half(available + 2, index.wrapping_add(1));
            }
            13 => store(device.registers + NOTIFY, low(random.below(3))),
            14 => drop(load(device.registers + random.pick(&REGISTERS))),
            _ if random.once_in(20) => store(device.registers + STATUS, 0),
            _ => {
                take_interrupts(&mut random, &mut kept);
                // Some of the shared ones go to the other processor from now on, or come to this one.
                for _ in 0..random.below(4) {
                    let interrupt = 32 + random.below(11);
                    let targets = random.pick(&[1, 2, 2]);
                    access(DISTRIBUTOR + 0x800 + interrupt, targets, 0, true);
                }
            }
        }
        for _ in 0..random.below(20_000) {
            core::hint::spin_loop();
        }
    }
    if let Some(taken) = kept {
        store(INTERFACE + 0x10, taken);
    }
    loop {
        call(STOP_PROCESSOR, 0, 0, 0);
    }
}

/// Turns over one bit within so many bytes.
fn flip(random: &mut Random, start: u64, bytes: u64) {
    let word = start + 8 * random.below(bytes / 8);
    poke(word, peek(word) ^ 1 << random.below(64));
}
