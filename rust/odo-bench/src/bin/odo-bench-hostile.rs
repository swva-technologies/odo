// SPDX-License-Identifier: MIT
//! Three guests of the bench in one program: one that attacks everything it can reach, one beside it that
//! notices if it is harmed, and one that a person types to and that attacks their terminal.
//!
//! The command line says which: `run=attack seed=N steps=M`, `run=watch` or `run=talk`.  The same seed makes the same
//! choices, though what the two processors of the attacker do at the same time falls differently each
//! time.  The attacker checks nothing: the bench writes down what it did and what became of it, and
//! `tests/HostileJudge.lean` asks the specifications about that.  `scripts/run_hostile_guest.py` runs
//! the first two, and `scripts/run_shared_console.py` the third.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
#[macro_use]
#[path = "../kernel.rs"]
mod kernel;

#[cfg(target_os = "none")]
#[path = "../attack.rs"]
mod attack;

#[cfg(target_os = "none")]
#[path = "../driver.rs"]
mod driver;

#[cfg(target_os = "none")]
#[path = "../line.rs"]
mod line;

#[cfg(target_os = "none")]
#[path = "../talk.rs"]
mod talk;

#[cfg(target_os = "none")]
#[path = "../watch.rs"]
mod watch;

#[cfg(target_os = "none")]
mod guest {
    #![allow(unsafe_code)]

    use core::fmt::Write;
    use core::panic::PanicInfo;

    use crate::kernel::{call, tree_bytes, Out};
    use crate::{attack, talk, watch};

    /// The call that ends the guest.
    const SYSTEM_OFF: u64 = 0x8400_0008;

    /// Where the guest begins, with its device tree.
    pub(crate) extern "C" fn main(tree: *const u8, _: u64) -> ! {
        let bytes = tree_bytes(tree).unwrap_or_default();
        if has(bytes, b"run=watch") {
            watch::run();
        } else if has(bytes, b"run=talk") {
            talk::run();
        } else if let (Some(seed), Some(steps)) = (after(bytes, b"seed="), after(bytes, b"steps="))
        {
            attack::run(seed, steps);
        } else {
            let _ = writeln!(Out, "hostile: no command line");
        }
        off()
    }

    /// Ends the guest.
    fn off() -> ! {
        loop {
            call(SYSTEM_OFF, 0, 0, 0);
        }
    }

    /// Neither guest lets an interrupt in.
    pub(crate) extern "C" fn interrupted() {}

    /// Whether the device tree has this word, which only the command line does.
    fn has(tree: &[u8], word: &[u8]) -> bool {
        tree.windows(word.len()).any(|window| window == word)
    }

    /// The number after this word in the command line.
    fn after(tree: &[u8], word: &[u8]) -> Option<u64> {
        let place = tree.windows(word.len()).position(|window| window == word)?;
        let digits = tree.get(place + word.len()..)?.iter();
        let digits = digits.take_while(|byte| byte.is_ascii_digit());
        Some(digits.fold(0, |number: u64, digit| {
            number
                .wrapping_mul(10)
                .wrapping_add(u64::from(digit - b'0'))
        }))
    }

    #[panic_handler]
    fn panic(info: &PanicInfo<'_>) -> ! {
        let _ = writeln!(Out, "hostile: FAILED: {info}");
        off()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {
    println!("run scripts/run_hostile_guest.py: this program needs the real target");
}
