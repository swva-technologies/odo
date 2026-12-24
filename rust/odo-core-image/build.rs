// SPDX-License-Identifier: GPL-3.0-or-later
//! Runs the specification's vector generator and, for the bare-metal target,
//! passes the linker script.  The vectors are made in every build and never
//! committed, so they cannot be older than the specification.

use core::error::Error;
use std::env;
use std::fs;
use std::path::PathBuf;

#[path = "../core-build/lake.rs"]
mod lake;

use lake::lake;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    for input in ["Odo", "tests", "lean-toolchain", "rust/core-build"] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }
    for core in [
        "Decode",
        "Elf",
        "Bundle",
        "Message",
        "Manifest",
        "WholeManifest",
        "Sha256",
        "WholeSha256",
        "Exit",
        "MemoryMap",
        "WholeMemoryMap",
        "Exception",
        "SystemRegister",
        "Power",
        "KernelImage",
    ] {
        // Builds what the generator imports as well.
        lake(&root, &["build", &format!("tests.{core}Vectors")])?;
        let generator = format!("tests/{core}Vectors.lean");
        let vectors = lake(&root, &["env", "lean", "--run", &generator])?;
        fs::write(
            out.join(format!("{}.vectors", core.to_lowercase())),
            vectors,
        )?;
    }

    let script = here.join("image.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
    }
    Ok(())
}
