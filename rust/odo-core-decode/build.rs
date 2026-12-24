// SPDX-License-Identifier: GPL-3.0-or-later
//! Compiles the proved core `Odo.Core.Decode` and links it into this crate.
//!
//! 1. Lake compiles the Lean module to C.
//! 2. The C compiler that ships in Lean's own toolchain compiles that C for
//!    the Rust target, so no other compiler is involved.
//! 3. The same toolchain's linker links the core alone, by `alone.ld`.  That
//!    fails if the core refers to anything outside itself: Lean's runtime, and
//!    with it Lean's allocator, is not there to be found.
//!
//! [`SYMBOL`] and [`SIGNATURE`] produce both the Rust declaration and a C
//! assertion on the function Lean generated, so the two sides of the call
//! cannot disagree.

use core::error::Error;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The Lean module, as a path under the repository root and Lake's output.
const MODULE: &str = "Odo/Core/Decode";
/// The symbol its `@[export]` names.
const SYMBOL: &str = "odo_core_decode";
/// The function's type, in Rust and in C.
const SIGNATURE: (&str, &str) = ("(esr: u64) -> u64", "uint64_t(uint64_t)");

fn main() {
    if let Err(e) = build() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}

fn build() -> Result<(), Box<dyn Error>> {
    let script = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?).join("alone.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    let root = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?)
        .join("../..")
        .canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    for input in [
        "Odo",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    ] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }

    let facet = format!("{}:c", MODULE.replace('/', "."));
    run(Command::new("lake")
        .args(["build", &facet])
        .current_dir(&root))?;
    let prefix = run(Command::new("lake")
        .args(["env", "lean", "--print-prefix"])
        .current_dir(&root))?;
    let toolchain = Path::new(prefix.trim());

    let (rust_type, c_type) = SIGNATURE;
    fs::write(
        out.join("extern.rs"),
        format!(
            "// SAFETY: a C assertion made from the same signature holds the function to\n\
             // it.  The function is pure: it takes and returns machine words, has no\n\
             // precondition and links against nothing, so it can reach no state.\n\
             unsafe extern \"C\" {{\n    pub(super) safe fn {SYMBOL}{rust_type};\n}}\n"
        ),
    )?;
    let source = out.join("core.c");
    let generated = root.join(".lake/build/ir").join(MODULE).with_extension("c");
    fs::write(
        &source,
        format!(
            "#include \"{}\"\n_Static_assert(__builtin_types_compatible_p(\
             __typeof__({SYMBOL}), {c_type}), \"{SYMBOL} is not {c_type}\");\n",
            generated.display()
        ),
    )?;

    let object = out.join("core.o");
    run(Command::new(toolchain.join("bin/clang"))
        .args(target_flags(&env::var("TARGET")?)?)
        .args([
            "-std=c11",
            "-O2",
            "-ffreestanding",
            "-nostdinc",
            "-ffunction-sections",
        ])
        .arg("-isystem")
        .arg(toolchain.join("include/clang"))
        .arg("-isystem")
        .arg(toolchain.join("include"))
        .arg("-c")
        .arg(&source)
        .arg("-o")
        .arg(&object))?;
    run(Command::new(toolchain.join("bin/ld.lld"))
        .args(["--gc-sections", "--entry", SYMBOL, "-T"])
        .arg(&script)
        .arg("-o")
        .arg(out.join("alone.elf"))
        .arg(&object))
    .map_err(|e| format!("the core {MODULE} does not stand alone: {e}"))?;

    let archive = out.join("libodo_core_decode_lean.a");
    if archive.exists() {
        fs::remove_file(&archive)?;
    }
    run(Command::new(toolchain.join("bin/llvm-ar"))
        .arg("rcs")
        .arg(&archive)
        .arg(&object))?;
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static=odo_core_decode_lean");
    Ok(())
}

/// The compiler flags that match a Rust target's code generation.
fn target_flags(target: &str) -> Result<&'static [&'static str], String> {
    match target {
        "aarch64-unknown-none-softfloat" => Ok(&[
            "--target=aarch64-unknown-none",
            "-mgeneral-regs-only",
            "-mstrict-align",
        ]),
        "aarch64-unknown-linux-gnu" => Ok(&["--target=aarch64-unknown-linux-gnu", "-fPIC"]),
        "x86_64-unknown-linux-gnu" => Ok(&["--target=x86_64-unknown-linux-gnu", "-fPIC"]),
        other => Err(format!("no compiler flags are recorded for {other}")),
    }
}

/// Runs a tool and returns its output, or what it said when it failed.
fn run(command: &mut Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let done = command.output().map_err(|e| {
        format!("{program}: {e} (scripts/setup_env.sh installs the Lean toolchain)")
    })?;
    let stdout = String::from_utf8_lossy(&done.stdout).into_owned();
    if done.status.success() {
        Ok(stdout)
    } else {
        Err(format!(
            "{program} failed:\n{stdout}{}",
            String::from_utf8_lossy(&done.stderr)
        ))
    }
}
