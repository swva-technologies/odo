// SPDX-License-Identifier: MIT
//! The screen, the keyboard and the pointer of a guest on the bench.
//!
//! On Odo the guest's own monitor serves them, the screen service draws the pictures, and the
//! input service says who hears.  The bench does the last two in `workplace.rs`, which this
//! tells what is on the guest's screen, and which says what the guest hears.

use odo_core_device_tree::WINDOW_POOL;
use odo_core_display::{Display, Queue as From};
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_virtio_input::{Event, Kind as Hears};
use odo_input::{Input, Queues};
use odo_monitor::{Machine, Queue, Virtio, QUEUE};
use odo_screen::{Pictures, Run, Screen};

use crate::hardware::{number, stop, Window};
use crate::queue::{Areas, Pool, SharedRings};
use crate::shown::{Drawing, ALONE};
use crate::trace::{self, Kind, Of};
use crate::workplace::{Picture, WORKPLACE};

/// The slots for pictures, each of which holds one that fills the screen: Linux's own console
/// has one, and the program in Linux makes another.
pub(crate) const SLOTS: usize = 4;
/// The bytes of one.
const SLOT: u64 = 0x30_0000;
/// The bytes of all of them.
pub(crate) const SLOTS_SIZE: u64 = 0xc0_0000;
const _: () = assert!(ALONE.size() == 0x30_0000 && 4 * SLOT == SLOTS_SIZE && SLOTS == 4);
/// The most pieces of memory that a picture is in.
const PIECES: usize = 256;
/// The events that a device keeps for a guest that does not take them.
const EVENTS: usize = 64;
/// The most requests, or events, done at once.
const AT_ONCE: usize = 4;
/// The words that a walk of a queue needs.
const WORDS: usize = QUEUE.div_ceil(64);
/// How many turns there are between two things that somebody does at a guest that attacks.
const TURNS: u64 = 16;
/// A device's queues, as its driver gave them.
type Places = [Option<Areas>; 2];

/// What somebody does as their `n`th: with keys, with the pointer, with its buttons and with its wheels.
fn made_up(n: u64) -> [Event; 3] {
    let low = |n: u64| u16::try_from(n % 0x8000).unwrap_or(0);
    let down = n / 8 % 2 == 0;
    let first = match n % 8 {
        // Each goes down once and then up.
        0..4 => {
            let code = 1 + low((n / 16 * 4 + n % 4) % 248);
            Event::Key { code, down }
        }
        4 => {
            let code = 0x110 + low(n / 16 % 3);
            Event::Key { code, down }
        }
        5 => Event::Wheel {
            sideways: down,
            steps: i32::from(low(n)) - 0x4000,
        },
        _ => Event::Across(low(n * 7919)),
    };
    [first, Event::Downwards(low(n * 104_729)), Event::Report]
}

/// The guest's screen.
struct Shown {
    slots: Slots,
    serving: Option<(Screen<SLOTS, PIECES, QUEUE, WORDS>, Places)>,
    /// Whether its queues may have something for it to do.
    waiting: bool,
}

/// The pictures' own memory.
struct Slots {
    of: Of,
    memory: Window,
    pool: Window,
}

impl Slots {
    /// One slot.
    fn slot(&self, slot: usize) -> Window {
        self.memory.part(number(slot) * SLOT, SLOT)
    }
}

impl Pictures for Slots {
    fn copy(&mut self, run: Run<'_>) {
        let from = run.piece.offset() + run.from;
        let words = [number(run.slot), from, run.to, run.length];
        self.of.note(Kind::COPY, &words);
        let slot = self.slot(run.slot);
        let mut done = 0;
        let mut room = [0; 4096];
        while done < run.length {
            let rest = usize::try_from(run.length - done).unwrap_or(usize::MAX);
            let size = rest.min(room.len());
            let bytes = room.get_mut(..size).unwrap_or_default();
            self.pool.read(from + done, bytes);
            slot.write(run.to + done, bytes);
            done += number(size);
        }
    }
}

/// The guest's keyboard or its pointer.
struct Heard {
    input: Input<EVENTS>,
    serving: Option<(Queues<QUEUE, WORDS>, Places)>,
    /// Whether there may be something to do for it.
    waiting: bool,
}

impl Heard {
    const fn new(kind: Hears) -> Self {
        Self {
            input: Input::new(kind),
            serving: None,
            waiting: false,
        }
    }

    /// Tells the guest some of what waits.  Whether more may wait.
    fn serve(
        &mut self,
        (guest, device): (usize, Virtio),
        map: &MemoryMap<1>,
        pool: Window,
        machine: &mut Machine,
    ) -> bool {
        let Self { input, serving, .. } = self;
        let Some((queues, places)) = serving else {
            return false;
        };
        let of = Of::device(guest, device);
        let [events, lights] = [0, 1].map(|queue| {
            let areas = places.get(queue).copied().flatten()?;
            let of = of.queue(queue);
            Some(SharedRings { pool, areas, of })
        });
        if events.is_some() {
            of.note(Kind::LOOKS, &[]);
        }
        let told = events
            .map(|mut rings| queues.tell(input, map, &mut rings, &mut Pool(pool, of), AT_ONCE));
        // Once the driver broke a rule in one queue, the other is not looked at.
        let whole = !matches!(told, Some(Err(_)));
        let ignored = lights
            .filter(|_| whole)
            .map(|mut rings| queues.ignore_lights(map, &mut rings, AT_ONCE));
        let (Ok(told), Ok(ignored)) = (told.transpose(), ignored.transpose()) else {
            *serving = None;
            of.broken(machine, device);
            return false;
        };
        let mut more = false;
        for served in told.into_iter().chain(ignored) {
            if served.signal {
                of.answered(machine, device);
            }
            more |= served.more;
        }
        more
    }
}

/// The three devices.
pub(crate) struct Desktop {
    /// Whose they are.
    guest: usize,
    drawing: Drawing,
    pool: Window,
    map: MemoryMap<1>,
    screen: Shown,
    /// The keyboard, and then the pointer.
    heard: [Heard; 2],
    /// How often the devices were served, for the one who types at a guest that attacks.
    turns: u64,
}

impl Desktop {
    /// The devices of a guest that has this pool, with this memory for its pictures.
    pub(crate) fn new(guest: usize, slots: Window, pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, WINDOW_POOL, pool.size()).is_err() {
            stop(format_args!("bench: no pool for the window"));
        }
        Self {
            guest,
            drawing: ALONE,
            pool,
            map,
            screen: Shown {
                slots: Slots {
                    of: Of::device(guest, Virtio::Screen),
                    memory: slots,
                    pool,
                },
                serving: None,
                waiting: false,
            },
            heard: [Heard::new(Hears::Keyboard), Heard::new(Hears::Pointer)],
            turns: 0,
        }
    }

    /// The keyboard or the pointer, if the device is one of them.
    fn heard(&mut self, device: Virtio) -> Option<&mut Heard> {
        let [keyboard, pointer] = &mut self.heard;
        match device {
            Virtio::Disk
            | Virtio::Screen
            | Virtio::Network
            | Virtio::Terminal
            | Virtio::Entropy
            | Virtio::Socket
            | Virtio::Variables => None,
            Virtio::Keyboard => Some(keyboard),
            Virtio::Pointer => Some(pointer),
        }
    }

    /// Before a run, in which the guest draws this: nothing is on the screen, and nothing was
    /// typed.
    pub(crate) fn clear(&mut self, drawing: Drawing) {
        self.drawing = drawing;
        for device in [Virtio::Screen, Virtio::Keyboard, Virtio::Pointer] {
            self.release(device);
        }
        for page in 0..SLOTS_SIZE / 4096 {
            self.screen.slots.memory.write(page * 4096, &[0; 4096]);
        }
        self.heard = [Heard::new(Hears::Keyboard), Heard::new(Hears::Pointer)];
    }

    /// Does some of what waits, and tells the machine what came of it.  Whether more may wait.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> bool {
        let served = self.screen.waiting;
        self.screen.waiting = served && self.serve_screen(machine);
        self.meet(served);
        let mut more = self.screen.waiting;
        let pool = self.pool;
        let devices = [Virtio::Keyboard, Virtio::Pointer];
        for (heard, device) in self.heard.iter_mut().zip(devices) {
            heard.waiting =
                heard.waiting && heard.serve((self.guest, device), &self.map, pool, machine);
            more |= heard.waiting;
        }
        more
    }

    fn serve_screen(&mut self, machine: &mut Machine) -> bool {
        let Shown { slots, serving, .. } = &mut self.screen;
        let Some((screen, places)) = serving else {
            return false;
        };
        let mut more = false;
        let device = Of::device(self.guest, Virtio::Screen);
        let queues = (0..).zip([From::Control, From::Cursor]);
        for ((queue, from), areas) in queues.zip(*places) {
            let Some(areas) = areas else { continue };
            let pool = self.pool;
            let of = device.queue(queue);
            let mut rings = SharedRings { pool, areas, of };
            let memory = &mut Pool(pool, of);
            let Ok(served) = screen.serve(from, &self.map, &mut rings, memory, slots, AT_ONCE)
            else {
                *serving = None;
                of.broken(machine, Virtio::Screen);
                return false;
            };
            if served.signal {
                of.answered(machine, Virtio::Screen);
            }
            more |= served.more;
        }
        more
    }

    /// Says what is on the guest's screen now, and takes what the guest is to hear.  `served` says
    /// that its driver may have drawn.
    fn meet(&mut self, served: bool) {
        let Shown { serving, .. } = &self.screen;
        let shown = serving.as_ref().and_then(|(screen, _)| {
            let shown = screen.display().shown()?;
            let (_, line) = screen.display().picture(shown.slot)?;
            Some((shown.slot, line, shown.part))
        });
        if served {
            let words = shown.map(|(slot, line, part)| {
                [number(slot), line, part.x, part.y, part.width, part.height]
            });
            let of = Of::device(self.guest, Virtio::Screen);
            of.note(Kind::SHOWN, words.as_ref().map_or(&[], |words| words));
        }
        if trace::is_of(self.guest) {
            self.turns += 1;
            if self.turns.is_multiple_of(TURNS) {
                made_up(self.turns / TURNS)
                    .into_iter()
                    .for_each(|event| self.hear(event));
            }
        }
        let mut taken = WORKPLACE.take();
        let Some(workplace) = taken.as_mut() else {
            return;
        };
        let picture = shown.map(|(slot, line, part)| Picture {
            memory: self.screen.slots.slot(slot),
            line,
            part,
        });
        workplace.show(self.guest, picture, served);
        workplace.hear(self.guest, |event| self.hear(event));
    }

    /// Somebody did this, and each of the two devices takes what is its own to tell.
    fn hear(&mut self, event: Event) {
        let bytes = [Hears::Keyboard, Hears::Pointer]
            .into_iter()
            .find_map(|kind| kind.encode(event));
        for (heard, device) in self
            .heard
            .iter_mut()
            .zip([Virtio::Keyboard, Virtio::Pointer])
        {
            let bytes = bytes.as_ref().map_or(&[][..], |bytes| bytes);
            Of::device(self.guest, device).bytes(Kind::TOLD, &[], bytes);
            heard.input.hear(event);
            heard.waiting = true;
        }
    }

    /// The guest's driver starts a device.
    pub(crate) fn start(&mut self, device: Virtio, features: u64, queues: [Option<Queue>; 2]) {
        let sizes = queues.map(|queue| queue.map(|queue| queue.size));
        let places = queues.map(|queue| queue.map(|queue| Areas::new(&queue, WINDOW_POOL)));
        if let Some(heard) = self.heard(device) {
            heard.input.restart();
            let queues = Queues::start(sizes, features);
            heard.serving = queues.map(|queues| (queues, places));
            heard.waiting = true;
        } else {
            let [width, height] = [self.drawing.width, self.drawing.height]
                .map(|size| u32::try_from(size).unwrap_or(0));
            let display = Display::new(SLOT, width, height);
            let screen = Screen::start(display, sizes, features);
            self.screen.serving = screen.map(|screen| (screen, places));
            self.screen.waiting = true;
        }
    }

    /// There may be buffers in a device's queues.
    pub(crate) fn notify(&mut self, device: Virtio) {
        match self.heard(device) {
            Some(heard) => heard.waiting = true,
            None => self.screen.waiting = true,
        }
    }

    /// Lets go of a device's queues and of what the guest attached to its pictures.
    pub(crate) fn release(&mut self, device: Virtio) {
        if let Some(heard) = self.heard(device) {
            heard.serving = None;
            heard.waiting = false;
        } else {
            self.screen.serving = None;
            self.screen.waiting = false;
        }
    }
}
