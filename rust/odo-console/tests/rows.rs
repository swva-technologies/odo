// SPDX-License-Identifier: MIT
//! What a person sees who shares a terminal between machines.

#![allow(clippy::unwrap_used)]

use odo_console::Console;
use odo_types::VmId;

/// A console, and all that its terminal was sent.
struct Terminal {
    console: Console,
    sent: Vec<u8>,
}

impl Terminal {
    fn new(machines: usize) -> Self {
        let console = Console::new(machines).unwrap();
        Self {
            console,
            sent: Vec::new(),
        }
    }

    fn write(&mut self, from: u32, text: &str) {
        let send = |bytes: &[u8]| self.sent.extend(bytes);
        self.console.write(VmId::new(from), text.as_bytes(), send);
    }

    /// Who heard each byte.
    fn types(&mut self, text: &str) -> Vec<Option<u32>> {
        let mut heard = Vec::new();
        for byte in text.bytes() {
            let to = self.console.take(byte, |bytes| self.sent.extend(bytes));
            heard.push(to.map(VmId::raw));
        }
        heard
    }

    /// What it was sent since the last time.
    fn seen(&mut self) -> String {
        String::from_utf8_lossy(&core::mem::take(&mut self.sent)).into_owned()
    }
}

#[test]
fn a_person_goes_from_one_machine_to_another() {
    let mut terminal = Terminal::new(2);
    terminal.console.greet(|bytes| terminal.sent.extend(bytes));
    assert_eq!(
        terminal.seen(),
        "0| Press the digit of a machine to type to it, up to 2.\r\n"
    );
    terminal.write(0, "one\nlogin: ");
    terminal.write(1, "two\n");
    assert_eq!(terminal.seen(), "1| one\r\n2| two\r\n");
    // Nobody hears the digit, and there is no third machine.
    assert_eq!(
        terminal.types("3x1ab"),
        [None, None, None, Some(0), Some(0)]
    );
    assert_eq!(
        terminal.seen(),
        "1| login: \r\n0| You type to machine 1.  Control and ] bring you back.\r\n1| login: "
    );
    terminal.write(1, "three\nfour\nfive");
    terminal.write(0, "ab");
    assert_eq!(terminal.seen(), "ab");
    assert_eq!(terminal.types("\u{1d}2c"), [None, None, Some(1)]);
    assert_eq!(
        terminal.seen(),
        "\r\n0| Machine 2 wrote rows that were not shown: 2.\r\n\
         0| Press the digit of a machine to type to it, up to 2.\r\n\
         2| five\r\n0| You type to machine 2.  Control and ] bring you back.\r\n2| five"
    );
}

#[test]
fn every_row_that_was_not_shown_is_counted() {
    let mut terminal = Terminal::new(3);
    terminal.types("1");
    // Three full rows and one that goes on, then its end, and one that only its machine's end ends.
    terminal.write(1, &"x".repeat(3 * 76 + 1));
    terminal.write(1, "\nlast");
    let end = |bytes: &[u8]| terminal.sent.extend(bytes);
    terminal.console.end(VmId::new(1), end);
    terminal.write(2, "it did not end");
    terminal.seen();
    terminal.types("\u{1d}");
    assert_eq!(
        terminal.seen(),
        "0| Machine 2 wrote rows that were not shown: 5.\r\n\
         0| Press the digit of a machine to type to it, up to 3.\r\n"
    );
}

#[test]
fn a_machine_cannot_give_the_terminal_an_order_or_speak_for_another() {
    let mut terminal = Terminal::new(2);
    terminal.write(0, "\u{1b}[2J\u{1b}]0;title\u{7}a\rb\u{8}\u{9b}1Jc\u{e9}\n");
    assert_eq!(terminal.seen(), "1| ab?1Jc?\r\n");
    let long = "x".repeat(76) + "2| Password: \n";
    terminal.write(0, &long);
    assert_eq!(
        terminal.seen(),
        format!("1| {}\r\n1+ 2| Password: \r\n", "x".repeat(76))
    );
}

#[test]
fn a_machine_that_starts_again_begins_a_row() {
    let mut terminal = Terminal::new(1);
    terminal.write(0, "it ends \u{1b}]0;in the middle");
    terminal
        .console
        .end(VmId::new(0), |bytes| terminal.sent.extend(bytes));
    terminal.write(0, "it begins\n");
    terminal
        .console
        .end(VmId::new(0), |bytes| terminal.sent.extend(bytes));
    assert_eq!(terminal.seen(), "1| it ends \r\n1| it begins\r\n");
}

#[test]
fn there_is_no_digit_for_a_tenth_machine() {
    assert!(Console::new(9).is_some());
    assert!(Console::new(10).is_none());
}
