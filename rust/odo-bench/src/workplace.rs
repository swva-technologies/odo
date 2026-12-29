// SPDX-License-Identifier: MIT
//! The one screen, keyboard and pointer in front of the guests on the bench.
//!
//! On Odo the screen service draws the windows and the input service says who hears.  Here the
//! bench does both, with the same code: `odo-compositor` and `odo-seat`.  Nobody sits there, so
//! once each guest shows its first picture, somebody made up chooses the windows in turn, types,
//! points and presses the chord.  Whatever a guest hears that was not meant for it, `odo-bench-init`
//! refuses.  After each step the bench draws the screen, and then looks whether each pixel is
//! what it is to be, without asking the code that drew it.
//!
//! A guest's own lock is taken before this one, and never after.

use odo_compositor::{Look, Pictures, Scene};
use odo_core_display::Part;
use odo_core_virtio_input::Event;
use odo_core_windows::Place;
use odo_seat::Control;
use odo_types::VmId;

use crate::described::Run;
use crate::hardware::{number, save, stop, Lock, Window, MOST_GUESTS};
use crate::interrupts;
use crate::shown::{place, Drawing, ALONE, BESIDE, POINTED};

/// The screen's size.
const WIDTH: usize = 1280;
const HEIGHT: usize = 1024;
/// The bytes of what is on it.
pub(crate) const FRAME: u64 = 0x50_0000;
/// The lines of the bar, and how far a frame reaches beyond its picture: left, right and below,
/// and above.
const BAR: usize = 24;
const EDGE: usize = 4;
const TITLE: usize = 20;
/// The most columns and lines of the drawn pointer.
const POINTER: (usize, usize) = (11, 14);
/// A place on the bar, and for each guest one that is not on its window: in a corner of the other's.
const ON_BAR: (usize, usize) = (3, 3);
const ELSEWHERE: [(usize, usize); MOST_GUESTS] = [(1200, 960), (100, 130), (100, 130)];

/// The codes of some keys and of the left button.
const ESCAPE: u16 = 1;
const CONTROL: u16 = 29;
const ALT: u16 = 56;
const LEFT: u16 = 0x110;
/// The keys that choose the windows, and one that no guest is to hear.
const DIGITS: [u16; MOST_GUESTS] = [2, 3, 4];
const UNHEARD: u16 = 34;

/// The most events that wait for a guest to look.
const EVENTS: usize = 128;

/// A guest's picture that is on its screen.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Picture {
    /// The memory that holds it, how many pixels are in a line there, and the part that is
    /// shown.
    pub(crate) memory: Window,
    pub(crate) line: u64,
    pub(crate) part: Part,
}

impl Picture {
    /// Reads pixels from a column and a line of the part that is shown, as far as it has them.
    fn read(&self, column: u64, line: u64, into: &mut [u32]) {
        let Part {
            x,
            y,
            width,
            height,
        } = self.part;
        if line >= height {
            return;
        }
        let left = usize::try_from(width.saturating_sub(column)).unwrap_or(0);
        let shown = left.min(into.len());
        let first = (y + line) * self.line + x + column;
        read(
            self.memory,
            first,
            into.get_mut(..shown).unwrap_or_default(),
        );
    }
}

/// How many pixels are copied at once.
const AT_ONCE: usize = 64;

/// Reads pixels, from number `first` of the memory on.
fn read(memory: Window, first: u64, into: &mut [u32]) {
    for (n, pixels) in (0..).zip(into.chunks_mut(AT_ONCE)) {
        let mut room = [0; 4 * AT_ONCE];
        let bytes = room.get_mut(..4 * pixels.len()).unwrap_or_default();
        memory.read(4 * (first + n * number(AT_ONCE)), bytes);
        for (pixel, bytes) in pixels.iter_mut().zip(bytes.as_chunks().0) {
            *pixel = u32::from_le_bytes(*bytes);
        }
    }
}

/// Writes them.
fn write(memory: Window, first: u64, from: &[u32]) {
    for (n, pixels) in (0..).zip(from.chunks(AT_ONCE)) {
        let mut room = [[0; 4]; AT_ONCE];
        for (bytes, pixel) in room.iter_mut().zip(pixels) {
            *bytes = pixel.to_le_bytes();
        }
        let bytes = room.as_flattened().get(..4 * pixels.len());
        memory.write(4 * (first + n * number(AT_ONCE)), bytes.unwrap_or_default());
    }
}

/// A guest with a window.
struct Seated {
    drawing: Drawing,
    look: Look,
    /// The first of the machine's processors that it has.
    processor: u32,
    picture: Option<Picture>,
    /// Which of the two pictures that it is to draw is there, from 1 on, or 0 for another.
    showing: usize,
    /// How many of them were seen.
    seen: usize,
    /// What it is to hear, and has not looked at.
    events: [Event; EVENTS],
    waiting: usize,
}

impl Seated {
    /// Looks for the picture that the guest is to draw next.  Whether it is there now.
    fn look(&mut self) -> bool {
        let Self { drawing, .. } = *self;
        let [width, height] = [drawing.width, drawing.height].map(number);
        let whole = Part {
            x: 0,
            y: 0,
            width,
            height,
        };
        let Some(picture) = self.picture.filter(|picture| picture.part == whole) else {
            return false;
        };
        let second = match self.seen {
            0 => false,
            1 => true,
            _ => return false,
        };
        let mut line = [0; WIDTH];
        let line = line.get_mut(..drawing.width).unwrap_or_default();
        let same = (0..drawing.height).all(|down| {
            picture.read(0, number(down), line);
            let expected = (down * drawing.width..).map(|n| drawing.pixel(n, second));
            line.iter()
                .zip(expected)
                .all(|(is, expected)| *is == expected)
        });
        if same {
            self.seen += 1;
            self.showing = self.seen;
        }
        same
    }

    /// Whether a pixel may be this in the guest's window.
    fn may_show(&self, column: usize, line: usize, pixel: u32) -> bool {
        let is = |second| {
            pixel
                == self
                    .drawing
                    .pixel(line * self.drawing.width + column, second)
        };
        match (self.picture, self.showing) {
            (None, _) => pixel == 0,
            // It may be drawing the second.
            (_, 1) => is(false) || is(true),
            (_, 2) => is(true),
            _ => true,
        }
    }
}

/// The guests' pictures, for the compositor.
struct Shown<'a>(&'a [Option<Seated>; MOST_GUESTS]);

impl Pictures for Shown<'_> {
    fn line(&mut self, machine: VmId, column: u64, line: u64, into: &mut [u32]) {
        let seated = (0..).zip(self.0).find(|(n, _)| name(*n) == machine);
        if let Some(picture) = seated.and_then(|(_, seated)| seated.as_ref()?.picture) {
            picture.read(column, line, into);
        }
    }
}

/// What the seat and the desk call a guest.
fn name(guest: usize) -> VmId {
    VmId::new(u32::try_from(guest + 1).unwrap_or(0))
}

const fn key(code: u16, down: bool) -> Event {
    Event::Key { code, down }
}

/// The screen, the keyboard and the pointer, and who is in front of them.
pub(crate) struct Workplace {
    frame: Window,
    control: Control<MOST_GUESTS>,
    guests: [Option<Seated>; MOST_GUESTS],
    /// The guest whose window is in front.
    front: usize,
}

/// The one there is, during a run whose guests have windows.
pub(crate) static WORKPLACE: Lock<Option<Workplace>> = Lock::new(None);

impl Workplace {
    /// One in front of a run's guests, if each has a window.
    pub(crate) fn new(frame: Window, run: &Run) -> Option<Self> {
        const ALONE_AT: &[(u64, u64)] = &[(100, 100)];
        const BESIDE_AT: &[(u64, u64)] = &[(60, 90), (420, 380)];
        let count = run.iter().flatten().count();
        let (drawings, places) = if count == 1 {
            (&[ALONE][..], ALONE_AT)
        } else {
            (&BESIDE[..], BESIDE_AT)
        };
        let [width, height] = [WIDTH, HEIGHT].map(number);
        let mut control = Control::new(width, height)
            .unwrap_or_else(|| stop(format_args!("bench: no screen of this size")));
        let mut guests = [const { None }; MOST_GUESTS];
        let described = run.iter().flatten().zip(drawings.iter().zip(places));
        for ((n, seated), (guest, (drawing, (x, y)))) in (0..).zip(&mut guests).zip(described) {
            let window = guest.window?;
            let wanted = Place {
                x: *x,
                y: *y,
                width: window.width,
                height: window.height,
            };
            if (wanted.width, wanted.height) != (number(drawing.width), number(drawing.height)) {
                stop(format_args!("bench: guest {n} draws another size"));
            }
            if control.open(name(n), window.hears, wanted).is_err() {
                stop(format_args!("bench: no window for guest {n}"));
            }
            *seated = Some(Seated {
                drawing: *drawing,
                look: Look {
                    machine: name(n),
                    name: window.name,
                    color: window.color,
                },
                processor: guest.first,
                picture: None,
                showing: 0,
                seen: 0,
                events: [Event::Report; EVENTS],
                waiting: 0,
            });
        }
        Some(Self {
            frame,
            control,
            guests,
            front: count.checked_sub(1)?,
        })
    }

    /// Whether every guest's window showed both pictures.
    pub(crate) fn has_seen_all(&self) -> bool {
        self.guests.iter().flatten().all(|guest| guest.seen == 2)
    }

    /// This is on a guest's screen now.  `drawn` says that the guest may have drawn there.
    pub(crate) fn show(&mut self, guest: usize, picture: Option<Picture>, drawn: bool) {
        let Some(Some(seated)) = self.guests.get_mut(guest) else {
            return;
        };
        if seated.picture != picture {
            seated.picture = picture;
            seated.showing = 0;
        } else if !drawn {
            return;
        }
        if !seated.look() {
            return;
        }
        if seated.seen == 2 {
            self.draw();
        } else if self.guests.iter().flatten().all(|guest| guest.seen > 0) {
            self.work();
        }
    }

    /// Gives a guest what it is to hear, in order, and forgets it.
    pub(crate) fn hear(&mut self, guest: usize, hear: impl FnMut(Event)) {
        if let Some(Some(seated)) = self.guests.get_mut(guest) {
            let waiting = core::mem::take(&mut seated.waiting);
            seated.events.iter().take(waiting).copied().for_each(hear);
        }
    }

    /// Somebody visits each window in turn, and then each again.
    fn work(&mut self) {
        self.draw();
        for again in [false, true] {
            for guest in 0..MOST_GUESTS {
                if let Some(Some(seated)) = self.guests.get(guest) {
                    let drawing = seated.drawing;
                    self.visit(guest, drawing, again);
                }
            }
        }
        for seated in self.guests.iter().flatten() {
            interrupts::call(seated.processor);
        }
    }

    /// Somebody chooses a window, uses it, and presses the chord.  `odo-bench-init` says what of
    /// it the guest is to hear.
    fn visit(&mut self, guest: usize, drawing: Drawing, again: bool) {
        let window = self.control.desk().place(name(guest));
        let Some((x, y)) = window.and_then(|window| {
            let [x, y] = [window.x, window.y].map(|place| usize::try_from(place).ok());
            x.zip(y)
        }) else {
            stop(format_args!("bench: guest {guest} has no window"));
        };
        let ([first, second], [here, there]) = (drawing.letters(), POINTED);
        if again && guest == 1 {
            // Its title, right of the other's window.
            self.point((x + drawing.width - 20, y - TITLE / 2));
            self.press(LEFT);
        } else {
            self.press(DIGITS.get(guest).copied().unwrap_or(UNHEARD));
        }
        self.front = guest;
        self.draw();
        if again {
            self.press(second);
            for outside in [Some(&ON_BAR), ELSEWHERE.get(guest)].into_iter().flatten() {
                self.point(*outside);
                self.wheels();
                self.press(LEFT);
            }
            self.point((x + there.0, y + there.1));
        } else {
            self.press(first);
            self.point((x + here.0, y + here.1));
            self.press(LEFT);
            self.wheels();
        }
        self.draw();
        if again && guest == 1 {
            save(c"screen", self.frame);
        }
        // The last key of the chord reaches nobody, and the others go up for the guest.
        for code in [CONTROL, ALT, ESCAPE] {
            self.take(&[key(code, true), Event::Report]);
        }
        // The guest hears nothing of these.
        for code in [ESCAPE, ALT, CONTROL] {
            self.take(&[key(code, false), Event::Report]);
        }
        self.press(UNHEARD);
        self.wheels();
        self.point(ON_BAR);
        self.draw();
    }

    /// Presses a key or a button, and lets go of it.
    fn press(&mut self, code: u16) {
        self.take(&[
            key(code, true),
            Event::Report,
            key(code, false),
            Event::Report,
        ]);
    }

    /// Moves the pointer to a pixel of the screen.
    fn point(&mut self, (x, y): (usize, usize)) {
        self.take(&[
            Event::Across(place(x, WIDTH)),
            Event::Downwards(place(y, HEIGHT)),
            Event::Report,
        ]);
    }

    /// Turns both wheels.
    fn wheels(&mut self) {
        for (sideways, steps) in [(false, -1), (true, 2)] {
            self.take(&[Event::Wheel { sideways, steps }, Event::Report]);
        }
    }

    /// The seat takes what the keyboard and the pointer say.
    fn take(&mut self, events: &[Event]) {
        let Self {
            control, guests, ..
        } = self;
        for event in events {
            control.take(*event, |said| {
                let mut named = (0..).zip(guests.iter_mut());
                let hears = named.find(|(n, _)| said.to == Some(name(*n)));
                if let Some((_, Some(seated))) = hears {
                    let Some(place) = seated.events.get_mut(seated.waiting) else {
                        stop(format_args!("bench: too many events wait for a guest"));
                    };
                    *place = said.event;
                    seated.waiting += 1;
                }
            });
        }
    }

    /// Draws the screen, and checks what is there.
    fn draw(&self) {
        let mut looks = [const { None }; MOST_GUESTS];
        for (look, seated) in looks.iter_mut().zip(&self.guests) {
            *look = seated.as_ref().map(|seated| seated.look);
        }
        let looks = looks.map(|look| {
            look.unwrap_or(Look {
                machine: VmId::new(0),
                name: [0; 16],
                color: 0,
            })
        });
        let windows = self.guests.iter().flatten().count();
        let scene = Scene {
            desk: self.control.desk(),
            looks: looks.get(..windows).unwrap_or_default(),
            focus: self.control.focus(),
            pointer: Some(self.control.pointer()),
        };
        let mut line = [0; WIDTH];
        for y in 0..HEIGHT {
            scene.draw(number(y), &mut line, &mut Shown(&self.guests));
            write(self.frame, number(y * WIDTH), &line);
        }
        let mut ground = [0];
        read(self.frame, number(BAR * WIDTH), &mut ground);
        for y in 0..HEIGHT {
            read(self.frame, number(y * WIDTH), &mut line);
            if let Some(x) = self.wrong(y, &line, ground) {
                save(c"screen", self.frame);
                stop(format_args!("bench: the screen is wrong at {x}, {y}"));
            }
        }
    }

    /// The first pixel of a line of the screen that is not what it is to be.
    fn wrong(&self, y: usize, line: &[u32], [ground]: [u32; 1]) -> Option<usize> {
        let focus = self.control.focus();
        let pointer = self.control.pointer();
        let near = |at: usize, from: u64, size| {
            usize::try_from(from).is_ok_and(|from| from <= at && at < from + size)
        };
        // The window in front is the first of these.
        let order = [self.front, 1 - self.front];
        let windows = order.map(|guest| {
            let seated = self.guests.get(guest)?.as_ref()?;
            let place = self.control.desk().place(seated.look.machine)?;
            let [left, top] = [place.x, place.y].map(|place| usize::try_from(place).ok());
            Some((seated, left?, top?))
        });
        (0..).zip(line).find_map(|(x, pixel)| {
            if near(x, pointer.0, POINTER.0) && near(y, pointer.1, POINTER.1) {
                return None;
            }
            let right = if y < BAR {
                // Its end has no letters.  It is of the color of the guest that hears, and of
                // no guest's if Odo does.
                let mut seated = self.guests.iter().flatten();
                x < WIDTH / 2
                    || seated.all(|seated| {
                        (*pixel == seated.look.color) == (focus == Some(seated.look.machine))
                    })
            } else {
                let mut windows = windows.iter().flatten();
                let owner = windows.find(|(seated, left, top)| {
                    let Drawing { width, height, .. } = seated.drawing;
                    x + EDGE >= *left
                        && x < left + width + EDGE
                        && y + TITLE >= *top
                        && y < top + height + EDGE
                });
                owner.map_or(*pixel == ground, |(seated, left, top)| {
                    let Drawing { width, height, .. } = seated.drawing;
                    if x < *left || x >= left + width || y >= top + height {
                        *pixel == seated.look.color
                    } else if y < *top {
                        // The title has letters.
                        x < left + width / 2 || *pixel == seated.look.color
                    } else {
                        seated.may_show(x - left, y - top, *pixel)
                    }
                })
            };
            (!right).then_some(x)
        })
    }
}
