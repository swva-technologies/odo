// SPDX-License-Identifier: GPL-3.0-or-later
//! Runs the Rust guest memory map against the fixture the Lean model is also
//! executed against (`tests/fixtures/guestmem_conformance.txt`).

#![allow(clippy::expect_used, clippy::panic)] // A test harness: a malformed fixture must fail loudly.

use odo_core_guestmem::{GuestMemMap, Region};
use odo_types::{Ipa, OdoError};

const FIXTURE: &str = include_str!("../../../tests/fixtures/guestmem_conformance.txt");
/// Must equal the fixture's `capacity` line; the map's capacity is a type
/// parameter, so the test checks the agreement rather than emulating it.
const CAPACITY: usize = 3;

fn hex(token: &str) -> u64 {
    let digits = token.strip_prefix("0x").expect("hex literal");
    u64::from_str_radix(digits, 16).expect("hex digits")
}

fn error_name(e: OdoError) -> &'static str {
    match e {
        OdoError::Misaligned => "misaligned",
        OdoError::InvalidRange => "invalid_range",
        OdoError::Overlap => "overlap",
        OdoError::CapacityExhausted => "capacity_exhausted",
        OdoError::NotFound => "not_found",
    }
}

#[test]
fn guestmem_matches_shared_fixture() {
    let mut capacity = None;
    let mut map: GuestMemMap<CAPACITY> = GuestMemMap::new();
    let mut checked = 0usize;
    for (n, line) in FIXTURE.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let tok: Vec<&str> = line.split_whitespace().collect();
        let at = n + 1;
        match tok.as_slice() {
            ["capacity", c] => capacity = Some(c.parse::<usize>().expect("capacity")),
            ["insert", base, len, expect @ ..] => {
                assert_eq!(capacity, Some(CAPACITY), "fixture line {at}: capacity");
                let got = Region::new(Ipa::new(hex(base)), hex(len)).and_then(|r| map.insert(r));
                let got = match got {
                    Ok(i) => format!("ok {i}"),
                    Err(e) => error_name(e).to_owned(),
                };
                assert_eq!(got, expect.join(" "), "fixture line {at}");
                checked += 1;
            }
            ["lookup", ipa, expect] => {
                let got = map
                    .lookup(Ipa::new(hex(ipa)))
                    .map_or_else(|| "none".to_owned(), |i| i.to_string());
                assert_eq!(got, *expect, "fixture line {at}");
                checked += 1;
            }
            _ => panic!("fixture line {at}: unrecognised `{line}`"),
        }
    }
    assert!(checked > 0, "fixture held no vectors");
}
