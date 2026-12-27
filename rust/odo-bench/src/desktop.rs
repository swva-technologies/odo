// SPDX-License-Identifier: MIT
//! The screen, the keyboard and the pointer of a guest on the bench.
//!
//! On Odo the guest's own monitor serves them, the screen service draws the pictures, and the
//! input service says who hears.  Here the bench does all of it.  It draws nothing: it looks
//! whether the picture that Linux is to draw is on the guest's screen.  It has no keyboard
//! either: once it saw the first picture, somebody types, points and presses the chord that
//! takes the focus away.

use odo_core_device_tree::WINDOW_POOL;
use odo_core_display::{Display, Queue as From};
use odo_core_focus::Seat;
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_virtio_input::{Event, Kind};
use odo_input::{Input, Queues};
use odo_monitor::{Machine, Queue, Virtio, QUEUE, QUEUES};
use odo_screen::{Pictures, Run, Screen};
use odo_types::VmId;

use crate::hardware::{number, stop, Window};
use crate::queue::{Areas, Pool, SharedRings};
use crate::shown::{pixel, HEIGHT, PICTURE, WIDTH};

/// The slots for pictures, each of which holds one that fills the screen: Linux's own console
/// has one, and the program in Linux makes another.
const SLOTS: usize = 4;
/// The bytes of all of them.
pub(crate) const SLOTS_SIZE: u64 = 0xc0_0000;
/// The most pieces of memory that a picture is in.
const PIECES: usize = 256;
/// The events that a device keeps for a guest that does not take them.
const EVENTS: usize = 64;
/// The most requests, or events, done at once.
const AT_ONCE: usize = 4;
/// The words that a walk of a queue needs.
const WORDS: usize = QUEUE.div_ceil(64);
/// The guest, to the seat.
const GUEST: VmId = VmId::new(1);

const fn key(code: u16, down: bool) -> Event {
    Event::Key { code, down }
}

/// What somebody does before and after the guest is given the focus again.
/// `odo-bench-init` says what of it the guest is to hear.
const BEFORE: [Event; 31] = [
    key(30, true),
    Event::Report,
    key(30, false),
    Event::Report,
    Event::Across(1000),
    Event::Downwards(2000),
    Event::Report,
    key(0x110, true),
    Event::Report,
    key(0x110, false),
    Event::Report,
    Event::Wheel {
        sideways: false,
        steps: -1,
    },
    Event::Report,
    Event::Wheel {
        sideways: true,
        steps: 2,
    },
    Event::Report,
    // Control, Alt and Escape: the last of them reaches nobody, and the others go up for the
    // guest.
    key(29, true),
    Event::Report,
    key(56, true),
    Event::Report,
    key(1, true),
    Event::Report,
    // The guest hears nothing of these.
    key(1, false),
    Event::Report,
    key(56, false),
    key(29, false),
    Event::Report,
    key(31, true),
    key(31, false),
    Event::Report,
    Event::Across(3),
    Event::Report,
];
const AFTER: [Event; 6] = [
    key(32, true),
    Event::Report,
    key(32, false),
    Event::Report,
    Event::Across(4000),
    Event::Report,
];

/// A device's queues, as its driver gave them.
type Places = [Option<Areas>; QUEUES];

/// The guest's screen.
struct Shown {
    slots: Slots,
    serving: Option<(Screen<SLOTS, PIECES, QUEUE, WORDS>, Places)>,
    /// How many of the two pictures were seen.
    seen: usize,
}

/// The pictures' own memory.
struct Slots {
    bytes: &'static mut [u8],
    pool: Window,
}

impl Slots {
    /// One slot.
    fn slot(&mut self, slot: usize) -> &mut [u8] {
        let from = slot * PICTURE;
        self.bytes.get_mut(from..from + PICTURE).unwrap_or_default()
    }
}

impl Pictures for Slots {
    fn copy(&mut self, run: Run<'_>) {
        let from = run.piece.offset() + run.from;
        let pool = self.pool;
        let range = usize::try_from(run.to)
            .ok()
            .zip(usize::try_from(run.length).ok());
        let slot = self.slot(run.slot);
        let Some(to) = range.and_then(|(to, length)| slot.get_mut(to..)?.get_mut(..length)) else {
            stop(format_args!("bench: a copy outside of its slot: {run:?}"));
        };
        pool.read(from, to);
    }
}

/// The guest's keyboard or its pointer.
struct Heard {
    input: Input<EVENTS>,
    serving: Option<(Queues<QUEUE, WORDS>, Places)>,
}

impl Heard {
    const fn new(kind: Kind) -> Self {
        Self {
            input: Input::new(kind),
            serving: None,
        }
    }
}

/// The three devices.
pub(crate) struct Desktop {
    pool: Window,
    map: MemoryMap<1>,
    screen: Shown,
    /// The keyboard, and then the pointer.
    heard: [Heard; 2],
    /// Whether each of the three may have something to do.
    waiting: [bool; 3],
}

/// A device's place among the three.
const fn place(device: Virtio) -> usize {
    match device {
        Virtio::Disk | Virtio::Screen => 0,
        Virtio::Keyboard => 1,
        Virtio::Pointer => 2,
    }
}

impl Desktop {
    /// The devices of a guest that has this pool, with this memory for its pictures.
    pub(crate) fn new(slots: &'static mut [u8], pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, WINDOW_POOL, pool.size()).is_err() {
            stop(format_args!("bench: no pool for the window"));
        }
        Self {
            pool,
            map,
            screen: Shown {
                slots: Slots { bytes: slots, pool },
                serving: None,
                seen: 0,
            },
            heard: [Heard::new(Kind::Keyboard), Heard::new(Kind::Pointer)],
            waiting: [false; 3],
        }
    }

    /// Before a run: nothing is on the screen, and nothing was typed.
    pub(crate) fn clear(&mut self) {
        for device in [Virtio::Screen, Virtio::Keyboard, Virtio::Pointer] {
            self.release(device);
        }
        self.screen.slots.bytes.fill(0);
        self.screen.seen = 0;
        self.heard = [Heard::new(Kind::Keyboard), Heard::new(Kind::Pointer)];
    }

    /// Whether both pictures were on the screen.
    pub(crate) const fn has_seen_all(&self) -> bool {
        self.screen.seen == 2
    }

    /// Does some of what waits, and tells the machine what came of it.  Whether more may wait.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> bool {
        if self.waiting[0] {
            self.waiting[0] = self.serve_screen(machine);
            self.look();
        }
        for (n, device) in [(1, Virtio::Keyboard), (2, Virtio::Pointer)] {
            self.waiting[n] = self.waiting[n] && self.serve_input(n, device, machine);
        }
        self.waiting != [false; 3]
    }

    fn serve_screen(&mut self, machine: &mut Machine) -> bool {
        let Shown { slots, serving, .. } = &mut self.screen;
        let Some((screen, places)) = serving else {
            return false;
        };
        let mut more = false;
        for (from, areas) in [From::Control, From::Cursor].into_iter().zip(*places) {
            let Some(areas) = areas else { continue };
            let pool = self.pool;
            let mut rings = SharedRings { pool, areas };
            let memory = &mut Pool(pool);
            let Ok(served) = screen.serve(from, &self.map, &mut rings, memory, slots, AT_ONCE)
            else {
                *serving = None;
                machine.broken(Virtio::Screen);
                return false;
            };
            if served.signal {
                machine.answered(Virtio::Screen);
            }
            more |= served.more;
        }
        more
    }

    fn serve_input(&mut self, n: usize, device: Virtio, machine: &mut Machine) -> bool {
        let Some(Heard { input, serving }) = self.heard.get_mut(n - 1) else {
            return false;
        };
        let Some((queues, places)) = serving else {
            return false;
        };
        let pool = self.pool;
        let [events, lights] = places.map(|areas| areas.map(|areas| SharedRings { pool, areas }));
        let told = events
            .map(|mut rings| queues.tell(input, &self.map, &mut rings, &mut Pool(pool), AT_ONCE));
        let ignored = lights.map(|mut rings| queues.ignore_lights(&self.map, &mut rings, AT_ONCE));
        let (Ok(told), Ok(ignored)) = (told.transpose(), ignored.transpose()) else {
            *serving = None;
            machine.broken(device);
            return false;
        };
        let mut more = false;
        for served in told.into_iter().chain(ignored) {
            if served.signal {
                machine.answered(device);
            }
            more |= served.more;
        }
        more
    }

    /// Looks for the picture that Linux is to draw next.  When the first is there, somebody uses
    /// the keyboard and the pointer.
    fn look(&mut self) {
        let Shown {
            slots,
            serving: Some((screen, _)),
            seen,
        } = &mut self.screen
        else {
            return;
        };
        let Some(shown) = screen.display().shown() else {
            return;
        };
        let part = shown.part;
        let whole = [0, 0, number(WIDTH), number(HEIGHT)];
        if *seen == 2 || [part.x, part.y, part.width, part.height] != whole {
            return;
        }
        let picture = slots.slot(shown.slot).as_chunks().0;
        let same = (0..)
            .zip(picture)
            .all(|(n, bytes)| u32::from_le_bytes(*bytes) == pixel(n, *seen == 1));
        if same {
            *seen += 1;
            if *seen == 1 {
                self.use_seat();
            }
        }
    }

    /// Somebody types and points, and the seat says what the guest hears.
    fn use_seat(&mut self) {
        let mut seat = Seat::new();
        let heard = &mut self.heard;
        let mut say = |said: odo_core_focus::Said| {
            if said.to == Some(GUEST) {
                for device in &mut *heard {
                    device.input.hear(said.event);
                }
            }
        };
        for events in [&BEFORE[..], &AFTER] {
            seat.turn_to(Some(GUEST), &mut say);
            for event in events {
                seat.take(*event, &mut say);
            }
        }
        self.waiting = [self.waiting[0], true, true];
    }

    /// The guest's driver starts a device.
    pub(crate) fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; QUEUES]) {
        let sizes = queues.map(|queue| queue.map(|queue| queue.size));
        let places = queues.map(|queue| queue.map(|queue| Areas::new(&queue, WINDOW_POOL)));
        let n = place(device);
        self.waiting[n] = true;
        if let Some(heard) = n.checked_sub(1).and_then(|n| self.heard.get_mut(n)) {
            heard.input.restart();
            let queues = Queues::start(sizes, features);
            heard.serving = queues.map(|queues| (queues, places));
        } else {
            let [width, height] = [WIDTH, HEIGHT].map(|size| u32::try_from(size).unwrap_or(0));
            let display = Display::new(number(PICTURE), width, height);
            let screen = Screen::start(display, sizes, features);
            self.screen.serving = screen.map(|screen| (screen, places));
        }
    }

    /// There may be buffers in a device's queues.
    pub(crate) fn notify(&mut self, device: Virtio) {
        self.waiting[place(device)] = true;
    }

    /// Lets go of a device's queues and of what the guest attached to its pictures.
    pub(crate) fn release(&mut self, device: Virtio) {
        let n = place(device);
        self.waiting[n] = false;
        match n.checked_sub(1).and_then(|n| self.heard.get_mut(n)) {
            Some(heard) => heard.serving = None,
            None => self.screen.serving = None,
        }
    }
}
