// SPDX-License-Identifier: GPL-3.0-or-later
//! Runs the specification's vector generator and, for the bare-metal target,
//! passes the linker script.  The vectors are made in every build and never
//! committed, so they cannot be older than the specification.

use core::error::Error;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    for input in ["Odo", "tests/DecodeVectors.lean", "lean-toolchain"] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }
    lake(&root, &["build", "Odo.Spec.Decode"])?;
    let vectors = lake(&root, &["env", "lean", "--run", "tests/DecodeVectors.lean"])?;
    fs::write(out.join("decode.vectors"), vectors)?;

    let script = here.join("image.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
    }
    Ok(())
}

/// Runs Lake at the repository root and returns its output.
fn lake(root: &PathBuf, arguments: &[&str]) -> Result<Vec<u8>, String> {
    let done = Command::new("lake")
        .args(arguments)
        .current_dir(root)
        .output()
        .map_err(|e| format!("lake: {e} (scripts/setup_env.sh installs the Lean toolchain)"))?;
    if done.status.success() {
        Ok(done.stdout)
    } else {
        Err(format!(
            "lake {arguments:?} failed:\n{}{}",
            String::from_utf8_lossy(&done.stdout),
            String::from_utf8_lossy(&done.stderr)
        ))
    }
}
