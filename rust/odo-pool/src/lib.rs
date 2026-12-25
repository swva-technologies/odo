// SPDX-License-Identifier: GPL-3.0-or-later
//! A fixed number of slots, in memory given at the start, for what a component
//! holds while it serves others.
//!
//! The slots are kept by Cada's proved core: a slot that is held is never
//! handed out again, and a name that no longer holds is always refused.  A pool
//! says which slots are held.  What belongs to a slot is the caller's, in an
//! array beside the pool, at [`Slot::index`].
//!
//! ```
//! use odo_pool::{words, Life, Pool, Ticket};
//! use odo_types::Untrusted;
//!
//! struct Requests; // the kind of this pool's slots
//!
//! let mut life = Life::new(1).unwrap(); // the component's first start
//! let mut memory = [0; words(64)];
//! let mut pool = Pool::<Requests>::start(&mut life, &mut memory, 64).unwrap();
//!
//! let slot = pool.take().unwrap();
//! let sent = slot.ticket().to_words(); // may leave the component
//! let back = Untrusted::new(sent);
//! assert_eq!(pool.resolve(back), Ok(slot.index()));
//! pool.release(slot).unwrap();
//! assert!(pool.resolve(Untrusted::new(sent)).is_err());
//! ```
//!
//! # Two kinds of name
//!
//! Inside the component a slot is a [`Slot`], which has one holder.  Giving it
//! back twice does not compile:
//!
//! ```compile_fail,E0382
//! # use odo_pool::{words, Life, Pool};
//! # let mut life = Life::new(1).unwrap();
//! # let mut memory = [0; words(4)];
//! # let mut pool = Pool::<()>::start(&mut life, &mut memory, 4).unwrap();
//! let slot = pool.take().unwrap();
//! let _ = pool.release(slot);
//! let _ = pool.release(slot);
//! ```
//!
//! Neither does copying it:
//!
//! ```compile_fail,E0599
//! # use odo_pool::{words, Life, Pool};
//! # let mut life = Life::new(1).unwrap();
//! # let mut memory = [0; words(4)];
//! # let mut pool = Pool::<()>::start(&mut life, &mut memory, 4).unwrap();
//! let slot = pool.take().unwrap();
//! let copy = slot.clone();
//! ```
//!
//! Outside the component a slot is a [`Ticket`], two words that anyone can copy
//! or make up.  The first names the pool, and no two pools share it, in this
//! [`Life`] of the component or in another.  The second is the core's handle,
//! which ends when the slot is given back.  So a ticket is refused when its slot
//! was given back, when it is another pool's, and when the component has
//! started again since.
//!
//! # Safety
//!
//! This crate contains no `unsafe` code (`#![forbid(unsafe_code)]`).

#![no_std]
#![forbid(unsafe_code)]

use core::fmt;
use core::ops::RangeInclusive;

use cada_pool::Handle;
use odo_types::{OdoError, Untrusted};
use odo_untrusted::open;

/// The most slots a pool can have.
pub const MOST_SLOTS: u32 = 1 << 16;

/// How many words of memory a pool of `slots` slots needs.
#[must_use]
pub const fn words(slots: usize) -> usize {
    // The core's fixed words, one for each slot, a bit for each, and one more
    // for the slot a call hands out.
    21 + slots + slots.div_ceil(64) + 1
}

/// One run of the component, from its start to its stop.  It names the pools.
///
/// A component has one, made at its start.
#[derive(Debug)]
pub struct Life(RangeInclusive<u64>);

impl Life {
    /// The life with this number.  Whoever starts the component gives it a
    /// number it had in no earlier start, because the component itself remembers
    /// nothing.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if the number needs more than 48 bits.
    pub fn new(number: u64) -> Result<Self, OdoError> {
        let first = number.checked_mul(1 << 16).ok_or(OdoError::InvalidRange)?;
        Ok(Self(first..=first | 0xffff))
    }

    /// A name that no other pool has.
    fn name(&mut self) -> Result<u64, OdoError> {
        self.0.next().ok_or(OdoError::CapacityExhausted)
    }
}

/// The name of a slot as it leaves the component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket {
    pool: u64,
    slot: u64,
}

impl Ticket {
    /// The words to send.
    #[inline]
    #[must_use]
    pub const fn to_words(self) -> [u64; 2] {
        [self.pool, self.slot]
    }
}

/// A slot for a `T`, held by whoever has this value.
#[must_use = "a slot that is dropped stays taken"]
pub struct Slot<T> {
    slot: cada_pool::Slot<T>,
    pool: u64,
}

impl<T> Slot<T> {
    /// Which slot of its pool this is, from 0.
    #[inline]
    #[must_use]
    pub const fn index(&self) -> u16 {
        self.slot.index()
    }

    /// Its name for use outside the component.
    #[inline]
    #[must_use]
    pub const fn ticket(&self) -> Ticket {
        Ticket {
            pool: self.pool,
            slot: self.slot.handle().to_raw(),
        }
    }
}

impl<T> fmt::Debug for Slot<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Slot").field(&self.ticket()).finish()
    }
}

/// A pool of slots, each for a `T`.
pub struct Pool<'a, T> {
    slots: cada_pool::Pool<'a, T>,
    name: u64,
}

impl<'a, T> Pool<'a, T> {
    /// A pool with `capacity` free slots.  It keeps its state in the first
    /// [`words`]`(capacity)` words of `memory`, whatever they held.
    ///
    /// # Errors
    ///
    /// - [`OdoError::InvalidRange`] if `capacity` is not 1 to [`MOST_SLOTS`].
    /// - [`OdoError::CapacityExhausted`] if the memory is too small, or this life
    ///   has had 65,536 pools.
    pub fn start(life: &mut Life, memory: &'a mut [u64], capacity: u32) -> Result<Self, OdoError> {
        let slots = cada_pool::Pool::start(memory, capacity, 1).map_err(|e| match e {
            cada_pool::StartError::Shape => OdoError::InvalidRange,
            cada_pool::StartError::Memory(_) => OdoError::CapacityExhausted,
        })?;
        let name = life.name()?;
        Ok(Self { slots, name })
    }

    /// Takes the free slot with the lowest index.
    ///
    /// # Errors
    ///
    /// [`OdoError::CapacityExhausted`] if none is free.
    #[inline]
    pub fn take(&mut self) -> Result<Slot<T>, OdoError> {
        match self.slots.take() {
            Ok(slot) => Ok(Slot {
                slot,
                pool: self.name,
            }),
            Err(cada_pool::Exhausted) => Err(OdoError::CapacityExhausted),
        }
    }

    /// Gives a slot back.  Its tickets are refused from now on.
    ///
    /// # Errors
    ///
    /// The slot itself, if it is another pool's.
    #[inline]
    pub fn release(&mut self, slot: Slot<T>) -> Result<(), Slot<T>> {
        if slot.pool != self.name {
            return Err(slot);
        }
        self.slots
            .release_handle(slot.slot.handle())
            .map_err(|cada_pool::Stale| slot)
    }

    /// The index of the slot that a ticket names, if that slot is held and the
    /// ticket is of this holding.  The words came from outside, and any words may
    /// be asked about.
    ///
    /// # Errors
    ///
    /// [`OdoError::NotFound`] for every other pair of words.
    #[inline]
    pub fn resolve(&mut self, ticket: Untrusted<[u64; 2]>) -> Result<u16, OdoError> {
        let [pool, slot] = open(ticket);
        if pool != self.name {
            return Err(OdoError::NotFound);
        }
        self.slots
            .resolve(Handle::from_raw(slot))
            .map_err(|cada_pool::Stale| OdoError::NotFound)
    }
}

impl<T> fmt::Debug for Pool<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pool")
            .field("name", &self.name)
            .field("slots", &self.slots)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SLOTS: usize = 70;

    fn pool<'a>(life: &mut Life, memory: &'a mut [u64], capacity: u32) -> Pool<'a, ()> {
        Pool::start(life, memory, capacity).unwrap()
    }

    fn ask(pool: &mut Pool<'_, ()>, ticket: Ticket) -> Result<u16, OdoError> {
        pool.resolve(Untrusted::new(ticket.to_words()))
    }

    #[test]
    fn the_memory_a_pool_needs_is_what_the_core_says() {
        for slots in 1..=MOST_SLOTS {
            let core = cada_pool::Pool::<()>::words(slots, 1);
            assert_eq!(core, Some(words(usize::try_from(slots).unwrap())));
        }
    }

    #[test]
    fn a_pool_that_cannot_be_is_refused() {
        let mut life = Life::new(0).unwrap();
        let mut memory = [0; words(4)];
        let mut start = |capacity| Pool::<()>::start(&mut life, &mut memory, capacity).map(drop);
        assert_eq!(start(0), Err(OdoError::InvalidRange));
        assert_eq!(start(MOST_SLOTS + 1), Err(OdoError::InvalidRange));
        assert_eq!(start(5), Err(OdoError::CapacityExhausted));
        assert_eq!(start(4), Ok(()));
    }

    #[test]
    fn every_slot_is_handed_out_once_and_then_the_pool_is_exhausted() {
        let mut memory = [u64::MAX; words(SLOTS)];
        let mut pool = pool(&mut Life::new(0).unwrap(), &mut memory, 70);
        for index in 0..70 {
            assert_eq!(pool.take().unwrap().index(), index);
        }
        assert_eq!(pool.take().unwrap_err(), OdoError::CapacityExhausted);
    }

    #[test]
    fn a_ticket_ends_when_its_slot_is_given_back() {
        let mut memory = [0; words(4)];
        let mut pool = pool(&mut Life::new(0).unwrap(), &mut memory, 4);
        let old = pool.take().unwrap();
        let ticket = old.ticket();
        assert_eq!(ask(&mut pool, ticket), Ok(0));
        pool.release(old).unwrap();
        assert_eq!(ask(&mut pool, ticket), Err(OdoError::NotFound));
        // The same slot, held again.
        let new = pool.take().unwrap();
        assert_eq!(new.index(), 0);
        assert_eq!(ask(&mut pool, ticket), Err(OdoError::NotFound));
        assert_eq!(ask(&mut pool, new.ticket()), Ok(0));
    }

    #[test]
    fn a_component_that_restarts_refuses_every_ticket_from_before() {
        let mut memory = [0; words(4)];
        let mut tickets = [None; 8];
        let mut before = pool(&mut Life::new(1).unwrap(), &mut memory, 4);
        for held in tickets.chunks_mut(4) {
            let mut slots = [(); 4].map(|()| before.take().unwrap());
            for (ticket, slot) in held.iter_mut().zip(&mut slots) {
                *ticket = Some(slot.ticket());
            }
            let _ = slots.map(|slot| before.release(slot).unwrap());
        }
        // The same memory, and every slot held as it was then.
        let mut after = pool(&mut Life::new(2).unwrap(), &mut memory, 4);
        for _ in 0..2 {
            let slots = [(); 4].map(|()| after.take().unwrap());
            for ticket in tickets {
                assert_eq!(ask(&mut after, ticket.unwrap()), Err(OdoError::NotFound));
            }
            let _ = slots.map(|slot| after.release(slot).unwrap());
        }
    }

    #[test]
    fn a_slot_or_a_ticket_of_another_pool_is_refused() {
        let mut life = Life::new(0).unwrap();
        let (mut m, mut n) = ([0; words(4)], [0; words(4)]);
        let mut one = pool(&mut life, &mut m, 4);
        let mut other = pool(&mut life, &mut n, 4);
        let held = one.take().unwrap();
        let stray = other.take().unwrap();
        assert_eq!(held.index(), stray.index());
        assert_eq!(ask(&mut one, stray.ticket()), Err(OdoError::NotFound));
        let stray = one.release(stray).unwrap_err();
        assert_eq!(ask(&mut one, held.ticket()), Ok(0));
        other.release(stray).unwrap();
    }

    #[test]
    fn words_that_were_never_a_ticket_are_refused() {
        let mut memory = [0; words(2)];
        let mut pool = pool(&mut Life::new(3).unwrap(), &mut memory, 2);
        let [name, slot] = pool.take().unwrap().ticket().to_words();
        for bit in 0..64 {
            for ticket in [[name ^ (1 << bit), slot], [name, slot ^ (1 << bit)]] {
                let answer = pool.resolve(Untrusted::new(ticket));
                assert_eq!(answer, Err(OdoError::NotFound));
            }
        }
        assert_eq!(pool.resolve(Untrusted::new([name, slot])), Ok(0));
    }

    #[test]
    fn a_life_names_65536_pools_and_no_two_lives_share_a_name() {
        assert_eq!(Life::new(1 << 48).unwrap_err(), OdoError::InvalidRange);
        let mut last = Life::new((1 << 48) - 1).unwrap();
        assert_eq!(last.0.clone().last(), Some(u64::MAX));
        for _ in 0..1 << 16 {
            last.name().unwrap();
        }
        assert_eq!(last.name(), Err(OdoError::CapacityExhausted));
        let mut memory = [0; words(1)];
        assert!(Pool::<()>::start(&mut last, &mut memory, 1).is_err());
        let end = Life::new(6).unwrap().0.last().unwrap();
        assert_eq!(Life::new(7).unwrap().name(), Ok(end + 1));
    }
}
