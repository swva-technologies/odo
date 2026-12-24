// SPDX-License-Identifier: GPL-3.0-or-later
//! The real tools' output is accepted: `odo-rt`'s example components, as the
//! linker made them, in a bundle as `scripts/make_bundle.py` wrote it.

use std::path::PathBuf;
use std::process::Command;

use odo_core_bundle::{Bundle, Kind};
use odo_core_elf::{Permission, Program};

#[test]
#[ignore = "needs a release build of the examples for the target (Tier 3)"]
fn components_from_the_linker_load_from_a_bundle_from_the_tool() {
    let rust = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let examples = rust.join("target/aarch64-unknown-none-softfloat/release/examples");
    let output = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("bundle");
    let names = ["empty", "panicking", "overflowing"];
    let done = Command::new("python3")
        .arg(rust.join("../scripts/make_bundle.py"))
        .arg(&output)
        .args(names.map(|name| format!("component={}", examples.join(name).display())))
        .status()
        .unwrap();
    assert!(done.success());

    let bytes = std::fs::read(output).unwrap();
    let items: Vec<_> = Bundle::new(&bytes).unwrap().items().collect();
    assert_eq!(items.len(), names.len());
    for (item, name) in items.iter().zip(names) {
        assert_eq!(item.kind, Kind::Component);
        assert_eq!(item.contents, std::fs::read(examples.join(name)).unwrap());
        let program = Program::new(item.contents).unwrap();
        let segments: Vec<_> = program.segments().collect();
        assert_eq!(
            segments[0].permission,
            Permission::Write,
            "the stack is lowest"
        );
        let code = segments
            .iter()
            .find(|s| s.address == program.entry)
            .unwrap();
        assert_eq!(code.permission, Permission::Execute);
    }
}
