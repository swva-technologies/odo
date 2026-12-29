// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Manifest`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

/// The core's functions and their parameters.
const FUNCTIONS: [(&str, &[&str]); 25] = [
    ("odo_core_manifest_begin", &["magic", "length"]),
    (
        "odo_core_manifest_table",
        &["table", "start", "count", "length"],
    ),
    ("odo_core_manifest_domain", &["domains", "label", "reach"]),
    (
        "odo_core_manifest_flow",
        &["label", "reach", "other", "other_label"],
    ),
    ("odo_core_manifest_image", &["lowest", "item"]),
    (
        "odo_core_manifest_program",
        &[
            "used", "domains", "images", "domain", "image", "core", "priority", "budget", "period",
        ],
    ),
    (
        "odo_core_manifest_machine",
        &[
            "lowest",
            "programs",
            "images",
            "monitor",
            "image",
            "initramfs",
            "command_line",
            "flags",
            "address",
        ],
    ),
    (
        "odo_core_manifest_vcpu",
        &[
            "used", "machines", "machine", "core", "priority", "budget", "period",
        ],
    ),
    (
        "odo_core_manifest_region",
        &[
            "lowest", "programs", "machines", "base", "length", "usage", "guest", "owner",
        ],
    ),
    (
        "odo_core_manifest_share",
        &[
            "lowest",
            "programs",
            "regions",
            "region",
            "program",
            "write",
            "usage",
            "guest",
            "flags",
            "owner_label",
            "label",
        ],
    ),
    (
        "odo_core_manifest_interrupt",
        &["lowest", "programs", "machines", "number", "guest", "owner"],
    ),
    (
        "odo_core_manifest_channel",
        &[
            "lowest",
            "programs",
            "source",
            "target",
            "signal",
            "source_label",
            "target_label",
        ],
    ),
    (
        "odo_core_manifest_desktop",
        &["programs", "screen", "input"],
    ),
    (
        "odo_core_manifest_window",
        &[
            "lowest",
            "machines",
            "desktops",
            "machine",
            "name0",
            "name1",
            "color",
            "hears",
            "label",
            "screen_label",
            "input_label",
        ],
    ),
    (
        "odo_core_manifest_pictures",
        &[
            "regions", "region", "width", "height", "slots", "usage", "guest", "length", "domain",
            "home",
        ],
    ),
    (
        "odo_core_manifest_alike",
        &[
            "name0",
            "name1",
            "color",
            "region",
            "other_name0",
            "other_name1",
            "other_color",
            "other_region",
        ],
    ),
    ("odo_core_manifest_apart", &["address", "other"]),
    ("odo_core_manifest_tally", &["count", "machine", "owner"]),
    ("odo_core_manifest_processors", &["count"]),
    (
        "odo_core_manifest_piece",
        &[
            "offset", "machine", "flags", "address", "pictures", "length", "usage", "guest",
            "owner",
        ],
    ),
    (
        "odo_core_manifest_enough",
        &["size", "flags", "address", "pictures"],
    ),
    ("odo_core_manifest_disk", &["programs", "server", "sectors"]),
    (
        "odo_core_manifest_extent",
        &[
            "machines",
            "disks",
            "machine",
            "disk",
            "first",
            "count",
            "usage",
            "access",
            "changes",
            "sectors",
            "server_label",
            "label",
        ],
    ),
    (
        "odo_core_manifest_separate",
        &[
            "machine",
            "disk",
            "first",
            "count",
            "usage",
            "access",
            "changes",
            "other_machine",
            "other_disk",
            "other_first",
            "other_count",
            "other_usage",
            "other_access",
            "other_changes",
        ],
    ),
    ("odo_core_manifest_stored", &["flags", "extents", "kept"]),
];

fn main() {
    link(
        "Odo/Manifest/Impl",
        &FUNCTIONS.map(|(symbol, parameters)| Function { symbol, parameters }),
    );
}
