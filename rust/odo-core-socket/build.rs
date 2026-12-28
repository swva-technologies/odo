// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Socket`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Socket/Impl",
        &[
            Function {
                symbol: "odo_core_socket_judge",
                parameters: &[
                    "own",
                    "reach",
                    "source",
                    "destination",
                    "kind",
                    "readable",
                    "writable",
                ],
            },
            Function {
                symbol: "odo_core_socket_word",
                parameters: &[
                    "k",
                    "own",
                    "reset",
                    "piece",
                    "source",
                    "destination",
                    "ports",
                    "kind",
                    "flags",
                    "taken",
                ],
            },
            Function {
                symbol: "odo_core_socket_piece",
                parameters: &["left", "writable"],
            },
        ],
    );
}
