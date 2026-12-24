// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.KernelImage`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/KernelImage",
        &[
            Function {
                symbol: "odo_core_image_kernel",
                parameters: &["base", "size", "word1", "word2", "word7", "file"],
            },
            Function {
                symbol: "odo_core_image_initramfs",
                parameters: &["base", "size", "kernel", "word2", "file", "length"],
            },
            Function {
                symbol: "odo_core_image_tree",
                parameters: &[
                    "base",
                    "size",
                    "kernel",
                    "initramfs",
                    "initramfs_length",
                    "length",
                ],
            },
        ],
    );
}
