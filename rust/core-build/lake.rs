// SPDX-License-Identifier: GPL-3.0-or-later
//! Runs Lake, and other tools, from a build script.

use std::fs::{self, File};
use std::path::Path;
use std::process::Command;

/// Runs Lake at the repository root and returns its output.  Cargo runs build
/// scripts side by side, and two Lakes must not write one build directory, so
/// each waits for the one before.
pub(crate) fn lake(root: &Path, arguments: &[&str]) -> Result<String, String> {
    let directory = root.join(".lake");
    let turn = fs::create_dir_all(&directory)
        .and_then(|()| File::create(directory.join("build-script.lock")))
        .and_then(|file| file.lock().map(|()| file))
        .map_err(|e| format!("{}: {e}", directory.display()))?;
    let done = run(Command::new("lake").args(arguments).current_dir(root));
    drop(turn);
    done
}

/// Runs a tool and returns its output, or what it said when it failed.
pub(crate) fn run(command: &mut Command) -> Result<String, String> {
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
