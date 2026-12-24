// SPDX-License-Identifier: GPL-3.0-or-later
//! Lets a component find `component.ld`.  Cargo passes a search path on to
//! the programs that depend on this crate, and no other linker argument, so a
//! component's own build script names the file:
//! `cargo::rustc-link-arg-bins=-Tcomponent.ld`.

use core::error::Error;
use std::env;

fn main() -> Result<(), Box<dyn Error>> {
    let here = env::var("CARGO_MANIFEST_DIR")?;
    println!("cargo::rerun-if-changed=component.ld");
    println!("cargo::rustc-link-search={here}");
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-examples=-Tcomponent.ld");
    }
    Ok(())
}
