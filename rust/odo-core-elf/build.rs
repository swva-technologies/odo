// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Elf`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Elf",
        &[
            Function {
                symbol: "odo_core_elf_segments",
                parameters: &[
                    "identity", "padding", "machine", "table", "sizes", "counts", "length",
                ],
            },
            Function {
                symbol: "odo_core_elf_accept",
                parameters: &[
                    "lowest",
                    "length",
                    "kind",
                    "offset",
                    "address",
                    "file_bytes",
                    "bytes",
                ],
            },
        ],
    );
}
