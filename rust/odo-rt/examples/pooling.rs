// SPDX-License-Identifier: MIT
//! A component that hands out capability slots, takes them back and refuses a
//! stale ticket.  It returns if every answer was right and panics if one was not.

#![cfg_attr(target_os = "none", no_std, no_main)]

use odo_pool::{words, words_with_runs, Life, Pool};
use odo_rt::slots::SlotTable;
use odo_types::{OdoError, Untrusted};
use sele4n_sys::cap::Endpoint;
use sele4n_types::CPtr;

odo_rt::entry!(component, stack = 0x2000);

/// More than the core keeps in one word.
const SLOTS: u32 = 100;

fn component(argument: u64) {
    // No more than the 48 bits that a life's number has.
    assert!(pooling(argument >> 16).is_ok());
}

fn pooling(life: u64) -> Result<(), OdoError> {
    let mut life = Life::new(life)?;
    let mut memory = [u64::MAX; words(100).unwrap()];
    let mut table = SlotTable::<Endpoint>::new(&mut life, &mut memory, CPtr::from(16), SLOTS)?;
    for address in 16..116 {
        let slot = table.take()?;
        assert!(slot.address().raw() == address);
    }
    assert!(table.take().is_err());

    // Two slots side by side, for the halves of a divided block.
    let mut memory = [u64::MAX; words_with_runs(100, 2).unwrap()];
    let first = CPtr::from(16);
    let mut table = SlotTable::<Endpoint>::with_runs(&mut life, &mut memory, first, SLOTS, 2)?;
    for low in (16..116).step_by(2) {
        let mut next = low;
        table.take_run(2, |slot| {
            assert!(slot.address().raw() == next);
            next += 1;
        })?;
        assert!(next == low + 2);
    }
    assert!(table.take_run(2, |_| ()) == Err(OdoError::CapacityExhausted));

    let mut memory = [u64::MAX; words(2).unwrap()];
    let mut pool = Pool::<()>::start(&mut life, &mut memory, 2)?;
    let slot = pool.take()?;
    let ticket = slot.ticket().to_words();
    assert!(pool.resolve(Untrusted::new(ticket)) == Ok(0));
    assert!(pool.release(slot).is_ok());
    assert!(pool.take()?.index() == 0);
    assert!(pool.resolve(Untrusted::new(ticket)).is_err());
    Ok(())
}

#[cfg(not(target_os = "none"))]
fn main() {
    component(1 << 16);
}
