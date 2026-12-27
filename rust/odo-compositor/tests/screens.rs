// SPDX-License-Identifier: MIT
//! Whole screens, against who owns each pixel.

#![allow(clippy::as_conversions, clippy::indexing_slicing, clippy::unwrap_used)]

use odo_compositor::{Look, Pictures, Scene};
use odo_core_windows::{Desk, Owner, Place};
use odo_types::VmId;

const WIDTH: usize = 480;
const HEIGHT: usize = 300;
const RED: VmId = VmId::new(3);
const BLUE: VmId = VmId::new(8);

/// A machine's pixel says whose it is and where it is, and its highest byte is no part of it.
fn mark(machine: VmId, column: u64, line: u64) -> u32 {
    let column = u32::try_from(column).unwrap();
    let line = u32::try_from(line).unwrap();
    0xaa00_0000 | machine.raw() << 20 | line << 10 | column
}

/// The machines' pictures.  The second one has only 50 lines.
struct Marks;

impl Pictures for Marks {
    fn line(&mut self, machine: VmId, column: u64, line: u64, into: &mut [u32]) {
        if machine == BLUE && line >= 50 {
            return;
        }
        for (column, pixel) in (column..).zip(into) {
            *pixel = mark(machine, column, line);
        }
    }
}

fn look(machine: VmId, name: &str, color: u32) -> Look {
    let mut bytes = [0; 16];
    bytes[..name.len()].copy_from_slice(name.as_bytes());
    Look {
        machine,
        name: bytes,
        color,
    }
}

const COLORS: [u32; 2] = [0xd0_2020, 0x40_60f0];

fn looks() -> [Look; 2] {
    [
        look(RED, "work", COLORS[0]),
        look(BLUE, "bank-2", COLORS[1]),
    ]
}

/// Two windows, and the second covers a part of the first.
fn desk() -> Desk<4> {
    let mut desk = Desk::new(480, 300).unwrap();
    let place = |x, y| Place {
        x,
        y,
        width: 200,
        height: 120,
    };
    desk.open(RED, place(20, 60)).unwrap();
    desk.open(BLUE, place(150, 120)).unwrap();
    desk
}

fn screen(scene: &Scene<'_, 4>) -> Vec<Vec<u32>> {
    let draw = |y| {
        let mut line = vec![0xffff_ffff; WIDTH];
        scene.draw(y, &mut line, &mut Marks);
        line
    };
    (0..u64::try_from(HEIGHT).unwrap()).map(draw).collect()
}

/// The whole screen as one letter for each different pixel is too much to write down, so a text
/// is checked by the pixels that differ from the color behind it.
fn ink(screen: &[Vec<u32>], lines: core::ops::Range<usize>, color: u32) -> Vec<(usize, usize)> {
    let mut ink = Vec::new();
    for y in lines {
        ink.extend(
            (0..WIDTH)
                .filter(|x| screen[y][*x] != color)
                .map(|x| (x, y)),
        );
    }
    ink
}

#[test]
fn each_pixel_is_its_owners() {
    let desk = desk();
    let looks = looks();
    for focus in [None, Some(RED), Some(BLUE)] {
        let screen = screen(&Scene {
            desk: &desk,
            looks: &looks,
            focus,
            pointer: None,
        });
        for (y, line) in (0..).zip(&screen) {
            for (x, pixel) in (0..).zip(line) {
                match desk.at(x, y).unwrap().owner {
                    Owner::Picture { machine, line, .. } if machine == BLUE && line >= 50 => {
                        assert_eq!(*pixel, 0);
                    }
                    Owner::Picture {
                        machine,
                        column,
                        line,
                    } => assert_eq!(*pixel, mark(machine, column, line) & 0xff_ffff),
                    Owner::Frame(machine) => {
                        let color = COLORS[usize::from(machine == BLUE)];
                        assert!([color, 0, 0xff_ffff].contains(pixel));
                    }
                    Owner::Ground => assert_eq!(*pixel, 0x20_2830),
                    Owner::Bar => assert!(*pixel <= 0xff_ffff),
                }
            }
        }
    }
}

#[test]
fn the_bar_has_the_look_of_the_one_who_hears() {
    let desk = desk();
    let looks = looks();
    let mut scene = Scene {
        desk: &desk,
        looks: &looks,
        focus: Some(RED),
        pointer: None,
    };
    let of_red = screen(&scene);
    // All of it has the window's color, but for the name.
    let name = ink(&of_red, 0..24, COLORS[0]);
    assert!(!name.is_empty() && name.iter().all(|(x, _)| (6..6 + 4 * 12).contains(x)));
    // The frame has the same letters.
    let title = ink(&of_red, 40..56, COLORS[0]);
    let title: Vec<_> = title
        .into_iter()
        .filter(|(x, y)| desk.at(*x as u64, *y as u64).unwrap().owner == Owner::Frame(RED))
        .map(|(x, y)| (x - 20 + 6, y - 42 + 4))
        .collect();
    assert_eq!(name, title);
    // Without a machine that hears, both are listed and the rest of the bar is dark.
    scene.focus = None;
    let of_odo = screen(&scene);
    assert_eq!(of_odo[0][0], COLORS[0]);
    let second = 6 + 6 * 12 + 6;
    assert_eq!(of_odo[0][second - 1], 0x10_1010);
    assert_eq!(of_odo[0][second], COLORS[1]);
    assert_eq!(of_odo[0][second + 6 + 8 * 12], 0x10_1010);
    // The entry is the key, a space and the name.
    let entry = ink(&of_odo, 0..24, COLORS[0]);
    let entry: Vec<_> = entry
        .into_iter()
        .filter(|(x, _)| (6 + 24..6 + 6 * 12).contains(x))
        .map(|(x, y)| (x - 24, y))
        .collect();
    assert_eq!(name, entry);
}

#[test]
fn an_entry_that_does_not_fit_is_not_shown() {
    let mut desk = Desk::<4>::new(320, 200).unwrap();
    let place = Place {
        x: 0,
        y: 0,
        width: 10,
        height: 10,
    };
    desk.open(RED, place).unwrap();
    let looks = [
        look(RED, "a-name-of-sixtee", COLORS[0]),
        look(BLUE, "another-of-sixte", COLORS[1]),
    ];
    let scene = Scene {
        desk: &desk,
        looks: &looks,
        focus: None,
        pointer: None,
    };
    let mut line = [0; 320];
    scene.draw(0, &mut line, &mut Marks);
    assert_eq!(
        line.iter().filter(|p| **p == COLORS[0]).count(),
        6 + 18 * 12
    );
    assert!(!line.contains(&COLORS[1]));
}

#[test]
fn the_pointer_is_in_front_and_changes_nothing_else() {
    let desk = desk();
    let looks = looks();
    let scene = |pointer| Scene {
        desk: &desk,
        looks: &looks,
        focus: Some(BLUE),
        pointer,
    };
    let without = screen(&scene(None));
    for (x, y) in [(0, 0), (100, 100), (478, 295), (4096, 4096)] {
        let with = screen(&scene(Some((x, y))));
        let (x, y) = (usize::try_from(x).unwrap(), usize::try_from(y).unwrap());
        for (down, (old, new)) in without.iter().zip(&with).enumerate() {
            for (across, (old, new)) in old.iter().zip(new).enumerate() {
                let near = (x..x + 11).contains(&across) && (y..y + 14).contains(&down);
                assert!(near || old == new);
            }
        }
        if x < WIDTH {
            assert_eq!(with[y][x], 0);
        }
    }
}

#[test]
fn a_line_that_is_too_short_or_not_there_is_no_fault() {
    let desk = desk();
    let looks = looks();
    let scene = Scene {
        desk: &desk,
        looks: &looks,
        focus: None,
        pointer: Some((5, 5)),
    };
    for y in [0, 70, 299, 300, u64::MAX] {
        for length in [0, 1, 100, WIDTH + 10] {
            let mut line = vec![7; length];
            scene.draw(y, &mut line, &mut Marks);
            assert!(length <= WIDTH || line[WIDTH..].iter().all(|pixel| *pixel == 7));
        }
    }
}
