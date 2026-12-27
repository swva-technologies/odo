// SPDX-License-Identifier: MIT
//! A user at the seat, and what each machine hears.

#![allow(clippy::as_conversions, clippy::indexing_slicing, clippy::unwrap_used)]

use odo_core_virtio_input::Event;
use odo_core_windows::{Owner, Place};
use odo_seat::Control;
use odo_types::{OdoError, VmId};

const LEFT: VmId = VmId::new(1);
const RIGHT: VmId = VmId::new(2);
const DEAF: VmId = VmId::new(3);

type Heard = Vec<(Option<VmId>, Event)>;

const fn key(code: u16, down: bool) -> Event {
    Event::Key { code, down }
}

/// Three windows on a screen of 1024 by 768.  The second covers a part of the first.
fn control() -> Control<3> {
    let mut control = Control::new(1024, 768).unwrap();
    let place = |x, y| Place {
        x,
        y,
        width: 400,
        height: 300,
    };
    control.open(LEFT, true, place(50, 100)).unwrap();
    control.open(RIGHT, true, place(300, 200)).unwrap();
    control.open(DEAF, false, place(600, 460)).unwrap();
    control
}

fn take(control: &mut Control<3>, events: &[Event]) -> Heard {
    let mut heard = Vec::new();
    for event in events {
        control.take(*event, |said| heard.push((said.to, said.event)));
    }
    heard
}

/// Moves the pointer to a pixel of the screen.
fn to(x: u32, y: u32) -> [Event; 3] {
    let place = |pixel: u32, size: u32| u16::try_from((pixel * 2 + 1) * 0x4000 / size).unwrap();
    [
        Event::Across(place(x, 1024)),
        Event::Downwards(place(y, 768)),
        Event::Report,
    ]
}

fn press(code: u16) -> [Event; 4] {
    [
        key(code, true),
        Event::Report,
        key(code, false),
        Event::Report,
    ]
}

const CHORD: [Event; 3] = [key(29, true), key(56, true), key(1, true)];
const CHORD_UP: [Event; 3] = [key(1, false), key(56, false), key(29, false)];

/// What was said to one machine, without the ends of the reports.
fn of(heard: &Heard, machine: VmId) -> Vec<Event> {
    heard
        .iter()
        .filter(|(to, event)| *to == Some(machine) && *event != Event::Report)
        .map(|(_, event)| *event)
        .collect()
}

#[test]
fn a_digit_chooses_and_the_machine_does_not_hear_it() {
    let mut control = control();
    assert_eq!(control.focus(), None);
    let heard = take(&mut control, &press(30));
    assert!(heard.iter().all(|(to, _)| to.is_none()));
    let heard = take(&mut control, &press(2));
    assert_eq!(control.focus(), Some(LEFT));
    assert_eq!(of(&heard, LEFT), []);
    // It is in front now, and hears digits as any other key.
    assert!(matches!(
        control.desk().at(400, 300).unwrap().owner,
        Owner::Picture { machine: LEFT, .. }
    ));
    let heard = take(&mut control, &press(3));
    assert_eq!(of(&heard, LEFT), [key(3, true), key(3, false)]);
    assert_eq!(control.focus(), Some(LEFT));
}

#[test]
fn the_chord_leads_to_another_choice() {
    let mut control = control();
    take(&mut control, &press(2));
    let heard = take(&mut control, &CHORD);
    assert_eq!(control.focus(), None);
    assert_eq!(
        of(&heard, LEFT),
        [key(29, true), key(56, true), key(29, false), key(56, false)]
    );
    let heard = take(&mut control, &CHORD_UP);
    assert!(heard.iter().all(|(to, _)| to.is_none()));
    let mut heard = take(&mut control, &press(3));
    heard.extend(take(&mut control, &press(31)));
    assert_eq!(of(&heard, LEFT), []);
    assert_eq!(of(&heard, RIGHT), [key(31, true), key(31, false)]);
    // There is no fourth window, and the third may not hear.
    take(&mut control, &CHORD);
    take(&mut control, &CHORD_UP);
    take(&mut control, &press(5));
    take(&mut control, &press(4));
    assert_eq!(control.focus(), None);
    assert!(matches!(
        control.desk().at(650, 480).unwrap().owner,
        Owner::Picture { machine: DEAF, .. }
    ));
}

#[test]
fn a_click_chooses_and_the_machine_does_not_hear_it() {
    let mut control = control();
    let mut heard = take(&mut control, &to(60, 110));
    heard.extend(take(&mut control, &press(0x110)));
    assert_eq!(control.focus(), Some(LEFT));
    // It is told where the pointer is, and not of the button.
    let told = of(&heard, LEFT);
    assert!(matches!(told[..], [Event::Across(_), Event::Downwards(_)]));
    // On the ground there is nothing to choose, and a frame is its window's.
    take(&mut control, &CHORD);
    take(&mut control, &CHORD_UP);
    take(&mut control, &to(10, 700));
    take(&mut control, &press(0x110));
    assert_eq!(control.focus(), None);
    take(&mut control, &to(500, 185));
    take(&mut control, &press(0x110));
    assert_eq!(control.focus(), Some(RIGHT));
}

#[test]
fn a_machine_is_told_where_the_pointer_is_in_its_picture() {
    let mut control = control();
    take(&mut control, &press(2));
    for (column, line) in [(0, 0), (7, 299), (399, 0), (123, 45)] {
        let heard = take(&mut control, &to(50 + column, 100 + line));
        let [Event::Across(x), Event::Downwards(y)] = of(&heard, LEFT)[..] else {
            panic!("{heard:?}");
        };
        assert_eq!(u32::from(x) * 400 / 0x8000, column);
        assert_eq!(u32::from(y) * 300 / 0x8000, line);
    }
}

#[test]
fn nothing_outside_its_picture_is_told_to_a_machine() {
    let mut control = control();
    take(&mut control, &press(3));
    let wheel = [Event::Wheel {
        sideways: false,
        steps: 1,
    }];
    // The other window, a frame, the bar and the ground.
    for (x, y) in [(60, 110), (500, 185), (500, 5), (10, 700)] {
        let mut heard = take(&mut control, &to(x, y));
        heard.extend(take(&mut control, &press(0x110)));
        heard.extend(take(&mut control, &wheel));
        assert_eq!(of(&heard, RIGHT), []);
        assert_eq!(of(&heard, LEFT), []);
        assert_eq!(control.focus(), Some(RIGHT));
    }
    // A button that went down inside goes up wherever the pointer is.
    take(&mut control, &to(350, 250));
    let mut heard = take(&mut control, &[key(0x110, true), Event::Report]);
    heard.extend(take(&mut control, &to(500, 5)));
    heard.extend(take(&mut control, &[key(0x110, false), Event::Report]));
    assert_eq!(of(&heard, RIGHT), [key(0x110, true), key(0x110, false)]);
}

#[test]
fn a_machine_has_one_window_and_there_are_no_more_than_fit() {
    let mut control = control();
    let place = Place {
        x: 0,
        y: 0,
        width: 1,
        height: 1,
    };
    for machine in [LEFT, VmId::new(4)] {
        assert_eq!(
            control.open(machine, true, place),
            Err(OdoError::CapacityExhausted)
        );
    }
    assert!(Control::<1>::new(0, 0).is_none());
}

#[test]
fn a_window_that_shows_less_tells_places_of_the_whole_picture() {
    let mut control = Control::<1>::new(1024, 768).unwrap();
    let place = Place {
        x: 4,
        y: 44,
        width: 2000,
        height: 1000,
    };
    control.open(LEFT, true, place).unwrap();
    let mut heard = Vec::new();
    for event in press(2).into_iter().chain(to(504, 544)) {
        control.take(event, |said| heard.push((said.to, said.event)));
    }
    let [Event::Across(x), Event::Downwards(y)] = of(&heard, LEFT)[..] else {
        panic!("{heard:?}");
    };
    assert_eq!(u32::from(x) * 2000 / 0x8000, 500);
    assert_eq!(u32::from(y) * 1000 / 0x8000, 500);
}
