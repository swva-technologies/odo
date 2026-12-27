// SPDX-License-Identifier: MIT
//! Rust face of the proved core that says who hears the keyboard and the
//! pointer, `Odo.Core.Focus`.
//!
//! A [`Seat`] is one keyboard and one pointer, and the listener that hears them:
//! a machine, or Odo itself.  Its steps are those of `Odo.Spec.Focus.Seat`, and
//! [`Keys::settle`] runs the loop that `Odo.Refinement.Focus.say` states.
//! `event_reaches_focus_only` and `chord_reaches_nobody` say who is told, and
//! `focus_change_releases` that a machine without the focus believes that no key
//! is held, whatever was held when the focus changed.

#![no_std]

use odo_types::VmId;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// Something that the keyboard or the pointer says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The events since the last of these belong together.
    Report,
    /// A key or a button went down or up.
    Key {
        /// Its code in Linux's numbering.
        code: u16,
        /// It went down.
        down: bool,
    },
    /// The pointer is so far from the left.
    Across(u16),
    /// The pointer is so far from the top.
    Downwards(u16),
    /// A wheel turned: away from the user, or to the right if it is `sideways`.
    Wheel {
        /// It is the wheel for left and right.
        sideways: bool,
        /// How far.
        steps: i32,
    },
}

/// Who hears: a machine, or Odo itself if there is none.
pub type Listener = Option<VmId>;

/// What a listener is told.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Said {
    /// Who is told.
    pub to: Listener,
    /// What.
    pub event: Event,
}

/// Keys and buttons that are held.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Keys {
    /// The key with code `c` is bit `c % 64` of word `c / 64`.
    words: [u64; 5],
}

impl Keys {
    /// No key is held.
    #[must_use]
    pub const fn new() -> Self {
        Self { words: [0; 5] }
    }

    /// What someone who believes this believes after an event.
    pub fn hear(&mut self, event: Event) {
        if let Event::Key { code, down } = event {
            if let Some(word) = self.words.get_mut(usize::from(code >> 6)) {
                *word = linked::odo_core_focus_mark(code.into(), down.into(), *word);
            }
        }
    }

    /// Says what someone who believes `self` must be told to believe `now`: nothing if
    /// they are the same.  So a listener that lost some events can be told the truth.
    pub fn settle(&self, now: &Self, mut say: impl FnMut(Event)) {
        let mut any = false;
        for ((first, before), now) in (0_u16..).step_by(64).zip(self.words).zip(now.words) {
            let mut before = before;
            // Each round settles one key, and the last finds none.
            for _ in 0..=u64::BITS {
                let found = linked::odo_core_focus_differs(before, now);
                let Ok(found @ 0..128) = u16::try_from(found) else {
                    break;
                };
                let (bit, down) = (found & 63, found >= 64);
                before = linked::odo_core_focus_mark(bit.into(), down.into(), before);
                any = true;
                say(Event::Key {
                    code: first | bit,
                    down,
                });
            }
        }
        if any {
            say(Event::Report);
        }
    }

    /// The word that a key is in.
    fn word(&self, code: u16) -> u64 {
        self.words
            .get(usize::from(code >> 6))
            .copied()
            .unwrap_or_default()
    }
}

/// One keyboard, one pointer, and who hears them.
#[derive(Clone, Debug, Default)]
pub struct Seat {
    focus: Listener,
    /// The keys that are held.
    down: Keys,
    /// Those that the listener was told of.
    told: Keys,
}

impl Seat {
    /// A seat at the start: Odo hears, and no key is held.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            focus: None,
            down: Keys::new(),
            told: Keys::new(),
        }
    }

    /// Who hears.
    #[must_use]
    pub const fn focus(&self) -> Listener {
        self.focus
    }

    /// The keys that a listener must take to be held: none unless it has the focus.
    #[must_use]
    pub fn belief(&self, listener: Listener) -> Keys {
        if listener == self.focus {
            self.told.clone()
        } else {
            Keys::new()
        }
    }

    /// Gives the focus to a listener.  The one that loses it is told that its keys
    /// went up.
    pub fn turn_to(&mut self, listener: Listener, mut say: impl FnMut(Said)) {
        if listener == self.focus {
            return;
        }
        let to = core::mem::replace(&mut self.focus, listener);
        core::mem::take(&mut self.told).settle(&Keys::new(), |event| say(Said { to, event }));
    }

    /// Takes an event from the keyboard or the pointer.
    pub fn take(&mut self, event: Event, mut say: impl FnMut(Said)) {
        let to = self.focus;
        let Event::Key { code, down } = event else {
            return say(Said { to, event });
        };
        let [first, second, ..] = self.down.words;
        let answer = linked::odo_core_focus_key(
            code.into(),
            down.into(),
            self.down.word(code),
            self.told.word(code),
            first,
            second,
        );
        // A key that goes up is up even if nobody was told that it went down.
        if answer != 0 || !down {
            self.down.hear(event);
        }
        match answer {
            0 => {}
            1 => {
                self.told.hear(event);
                say(Said { to, event });
            }
            _ => self.turn_to(None, say),
        }
    }
}
