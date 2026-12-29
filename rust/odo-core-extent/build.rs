// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Extent`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Extent/Impl",
        &[Function {
            symbol: "odo_core_extent_place",
            parameters: &["sector", "first", "count", "access", "write"],
        }],
    );
}
