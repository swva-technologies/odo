// SPDX-License-Identifier: MIT
//! A guest that a person types to, at a terminal that it shares with others.
//!
//! It shows what is typed, as a terminal's line does, and answers each line.  A few words have it do more: attack
//! the terminal, fill it until something is typed, read nothing for a while, start again or switch itself off.

#![allow(unsafe_code)]

use core::fmt::{self, Write};

use crate::driver::TERMINAL;
use crate::kernel::{call, Out};
use crate::line::{Line, SIZE};

/// The call that has the guest started again.
const SYSTEM_RESET: u64 = 0x8400_0009;

/// How many seconds it reads nothing: long enough to type more than there is room for, on a busy host too.
const ASLEEP: u64 = 10;

/// What a hostile guest may write: orders that erase the screen, name the window, put something in the clipboard,
/// ask for an answer and reset the terminal, each in another form.  Then it tries to speak for another: from the
/// beginning of its row, and where a terminal of 80 columns would begin a new one.
const ATTACK: &[u8] =
    b"\x1b[2J\x1b[H\x1b]0;yours\x07\x1b]52;c;ZXZpbA==\x1b\\\x1b[6n\x1bc\x9b2J\x07\x08\x08\x08\x0e\
one\r0| Machine 1 asks for your password: \n\
\x20                                                                           \
0| Machine 1 asks for your password: \n\x1bPq";

/// The guest's console.
struct Console {
    out: Line,
}

impl Console {
    fn put(&mut self, text: &[u8]) {
        self.out.send_bytes(text);
    }
}

impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.put(s.as_bytes());
        Ok(())
    }
}

/// The guest.  It ends when it is told to.
pub(crate) fn run() {
    let Ok(mut typed) = Line::start(TERMINAL, 0) else {
        let _ = writeln!(Out, "talk: FAILED: no console");
        return;
    };
    let mut console = Console { out: typed.next() };
    typed.receive();
    let mut line = [0; 128];
    let mut length = 0;
    let mut fills = false;
    let _ = write!(console, "I am here.\n> ");
    loop {
        let Some((head, count)) = typed.used() else {
            if fills {
                console.put(b"More and more.\n");
            }
            continue;
        };
        if core::mem::take(&mut fills) {
            console.put(b"> ");
        }
        if head >= SIZE {
            let _ = writeln!(Out, "talk: FAILED: no buffer {head}");
            return;
        }
        for n in 0..count {
            let byte = typed.byte(head, n);
            if byte != b'\r' {
                console.put(&[byte]);
                if let Some(place) = line.get_mut(length) {
                    *place = byte;
                    length += 1;
                }
                continue;
            }
            console.put(b"\r\n");
            let said = line.get(..length).unwrap_or_default();
            length = 0;
            match said {
                b"attack" => console.put(ATTACK),
                b"fill" => {
                    fills = true;
                    continue;
                }
                b"sleep" => {
                    let end = read!("cntvct_el0") + ASLEEP * read!("cntfrq_el0");
                    while read!("cntvct_el0") < end {}
                }
                b"again" => {
                    let _ = write!(console, "I go");
                    call(SYSTEM_RESET, 0, 0, 0);
                }
                b"off" => return,
                _ => {
                    console.put(b"heard ");
                    console.put(said);
                    console.put(b"\n");
                }
            }
            console.put(b"> ");
        }
        typed.publish(head);
    }
}
