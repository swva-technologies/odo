// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Sha256`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

/// The core's functions and their parameters.
const FUNCTIONS: [(&str, &[&str]); 7] = [
    ("odo_core_sha256_blocks", &["length"]),
    ("odo_core_sha256_input", &["word", "index", "length"]),
    ("odo_core_sha256_expand", &["p8", "p7", "p4", "p3", "p1"]),
    (
        "odo_core_sha256_round",
        &["ae", "bf", "cg", "dh", "t", "scheduled"],
    ),
    ("odo_core_sha256_add", &["p", "q"]),
    ("odo_core_sha256_initial", &["i"]),
    ("odo_core_sha256_output", &["p", "q", "half"]),
];

fn main() {
    link(
        "Odo/Core/Sha256",
        &FUNCTIONS.map(|(symbol, parameters)| Function { symbol, parameters }),
    );
}
