// SPDX-License-Identifier: MIT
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
//! let mut memory = [0; words(64).unwrap()];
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
//! # let mut memory = [0; words(4).unwrap()];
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
//! # let mut memory = [0; words(4).unwrap()];
//! # let mut pool = Pool::<()>::start(&mut life, &mut memory, 4).unwrap();
//! let slot = pool.take().unwrap();
//! let copy = slot.clone();
//! ```
//!
//! Outside the component a slot is a [`Ticket`], two words that anyone can copy
//! or make up.  The first names the pool, and no two pools share it, in this
//! [`Life`] of the component or in another.  The second is the core's handle,
//! which ends when the slot is given back.  The core compares both.  So a ticket
//! is refused when its slot was given back, when it is another pool's, and when
//! the component has started again since.
//!
//! A name is no secret, and a ticket can be guessed.  So a client that is not
//! trusted has a pool of its own.
//!
//! # Runs
//!
//! A pool from [`Pool::start_with_runs`] also hands out slots that lie side by
//! side ([`Pool::take_run`]), all of them or none.  Slots taken one at a time can
//! leave no run free although enough slots are.  A pool that must always have a
//! run is therefore kept for runs of one length, which divides 64, each given
//! back whole.
//!
//! # Safety
//!
//! This crate contains no `unsafe` code (`#![forbid(unsafe_code)]`).

#![no_std]
#![forbid(unsafe_code)]

use core::fmt;
use core::ops::RangeInclusive;

use cada_pool::Generations;
use odo_types::{OdoError, Untrusted};
use odo_untrusted::open;

/// The most slots a pool can have.
pub const MOST_SLOTS: u32 = 1 << 16;

/// The longest run a pool can hand out.
pub const LONGEST_RUN: u32 = 64;

/// How many words of memory a pool of `slots` slots needs.  See
/// [`words_with_runs`].
#[must_use]
pub const fn words(slots: u32) -> Option<usize> {
    words_with_runs(slots, 1)
}

/// How many words of memory a pool of `slots` slots needs if it hands out runs of
/// up to `longest`.  `None` if there can be no such pool.  This is Cada's answer.
///
/// It is a constant, for the length of an array.  There the size of a pool that
/// cannot be does not compile:
///
/// ```compile_fail,E0080
/// let memory = [0_u64; odo_pool::words(0).unwrap()];
/// ```
#[must_use]
pub const fn words_with_runs(slots: u32, longest: u32) -> Option<usize> {
    cada_pool::Pool::<()>::words(slots, longest)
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
pub struct Ticket(cada_pool::Ticket);

impl Ticket {
    /// The words to send.
    #[inline]
    #[must_use]
    pub const fn to_words(self) -> [u64; 2] {
        self.0.to_words()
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
        Ticket(cada_pool::Ticket::from_words([
            self.pool,
            self.slot.handle().to_raw(),
        ]))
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
        Self::start_with_runs(life, memory, capacity, 1)
    }

    /// A pool that can also hand out runs of up to `longest` slots.  It needs
    /// [`words_with_runs`]`(capacity, longest)` words of `memory`.
    ///
    /// # Errors
    ///
    /// Those of [`start`](Self::start), and [`OdoError::InvalidRange`] if
    /// `longest` is not 1 to [`LONGEST_RUN`], or is more than `capacity`.
    pub fn start_with_runs(
        life: &mut Life,
        memory: &'a mut [u64],
        capacity: u32,
        longest: u32,
    ) -> Result<Self, OdoError> {
        if longest > LONGEST_RUN {
            return Err(OdoError::InvalidRange);
        }
        // The core checks both again.  Here they keep a start that fails from using
        // up a name.
        let words = words_with_runs(capacity, longest).ok_or(OdoError::InvalidRange)?;
        if memory.len() < words {
            return Err(OdoError::CapacityExhausted);
        }
        let name = life.name()?;
        cada_pool::Pool::start_named(memory, capacity, longest, Generations::ALL, name)
            .map(|slots| Self { slots })
            .map_err(|e| match e {
                cada_pool::StartError::Shape => OdoError::InvalidRange,
                cada_pool::StartError::Memory(_) => OdoError::CapacityExhausted,
            })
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
                pool: self.slots.name(),
            }),
            Err(cada_pool::Exhausted) => Err(OdoError::CapacityExhausted),
        }
    }

    /// Takes `length` free slots that lie side by side, and passes them to `give`,
    /// the lowest index first.  Each is given back by itself.
    ///
    /// All of a run is in one group of 64 slots, the first of which has an index
    /// that 64 divides.  This looks at every group, so it is not for a guest exit
    /// or an I/O path.
    ///
    /// # Errors
    ///
    /// No slot is taken, and `give` is not called:
    ///
    /// - [`OdoError::InvalidRange`] if `length` is 0 or more than the pool was
    ///   started for.
    /// - [`OdoError::CapacityExhausted`] if no group has such a run free.
    pub fn take_run(&mut self, length: u32, mut give: impl FnMut(Slot<T>)) -> Result<(), OdoError> {
        let pool = self.slots.name();
        self.slots
            .take_run(length, |slot| give(Slot { slot, pool }))
            .map_err(|e| match e {
                cada_pool::RunError::Length => OdoError::InvalidRange,
                cada_pool::RunError::Exhausted => OdoError::CapacityExhausted,
            })
    }

    /// Gives a slot back.  Its tickets are refused from now on.
    ///
    /// # Errors
    ///
    /// The slot itself, if it is another pool's.
    #[inline]
    pub fn release(&mut self, slot: Slot<T>) -> Result<(), Slot<T>> {
        self.slots
            .release_ticket(slot.ticket().0)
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
        let ticket = cada_pool::Ticket::from_words(open(ticket));
        self.slots
            .resolve_ticket(ticket)
            .map_err(|cada_pool::Stale| OdoError::NotFound)
    }
}

impl<T> fmt::Debug for Pool<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pool")
            .field("name", &self.slots.name())
            .field("slots", &self.slots)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SLOTS: u32 = 70;

    fn pool<'a>(life: &mut Life, memory: &'a mut [u64], capacity: u32) -> Pool<'a, ()> {
        Pool::start(life, memory, capacity).unwrap()
    }

    fn ask(pool: &mut Pool<'_, ()>, ticket: Ticket) -> Result<u16, OdoError> {
        pool.resolve(Untrusted::new(ticket.to_words()))
    }

    /// The indices of a run, lowest first, and the slots.
    fn run<const N: usize>(pool: &mut Pool<'_, ()>) -> Result<[Slot<()>; N], OdoError> {
        let mut slots = [(); N].map(|()| None);
        let mut free = slots.iter_mut();
        pool.take_run(N.try_into().unwrap(), |slot| {
            *free.next().unwrap() = Some(slot);
        })?;
        assert!(free.next().is_none());
        Ok(slots.map(Option::unwrap))
    }

    #[test]
    fn a_run_is_side_by_side_or_nothing() {
        let mut memory = [u64::MAX; words_with_runs(SLOTS, 4).unwrap()];
        let life = &mut Life::new(0).unwrap();
        let mut pool = Pool::<()>::start_with_runs(life, &mut memory, 70, 4).unwrap();
        for bad in [0, 5, 64, u32::MAX] {
            let refused = pool.take_run(bad, |_| panic!("a slot of a refused run"));
            assert_eq!(refused, Err(OdoError::InvalidRange));
        }
        // Three single slots, and the middle one back: the gap is too small.
        let [_a, b, _c] = [(); 3].map(|()| pool.take().unwrap());
        pool.release(b).unwrap();
        let four = run::<4>(&mut pool).unwrap();
        assert_eq!(four.each_ref().map(Slot::index), [3, 4, 5, 6]);
        for slot in &four {
            assert_eq!(ask(&mut pool, slot.ticket()), Ok(slot.index()));
        }
        // One slot of it goes back by itself, and its ticket ends.
        let [_, second, _, _] = four;
        let ticket = second.ticket();
        pool.release(second).unwrap();
        assert_eq!(ask(&mut pool, ticket), Err(OdoError::NotFound));
    }

    #[test]
    fn a_run_does_not_cross_a_group_of_64() {
        let mut memory = [0; words_with_runs(SLOTS, 4).unwrap()];
        let life = &mut Life::new(0).unwrap();
        let mut pool = Pool::<()>::start_with_runs(life, &mut memory, 70, 4).unwrap();
        for _ in 0..62 {
            let _ = pool.take().unwrap();
        }
        // 62 and 63 are free, and so are 64 to 69.
        let four = run::<4>(&mut pool).unwrap();
        assert_eq!(four.map(|slot| slot.index()), [64, 65, 66, 67]);
        // Four slots are free, in two pairs, so there is no run of four.
        let refused = pool.take_run(4, |_| panic!("a slot of a refused run"));
        assert_eq!(refused, Err(OdoError::CapacityExhausted));
        for index in [62, 63, 68, 69] {
            assert_eq!(pool.take().unwrap().index(), index);
        }
    }

    #[test]
    fn a_pool_kept_for_runs_of_one_length_has_one_while_it_has_slots() {
        let mut memory = [0; words_with_runs(64, 4).unwrap()];
        let life = &mut Life::new(0).unwrap();
        let mut pool = Pool::<()>::start_with_runs(life, &mut memory, 64, 4).unwrap();
        for round in 0..16 {
            let mut runs = [(); 16].map(|()| Some(run::<4>(&mut pool).unwrap()));
            assert!(pool.take().is_err());
            // Any one given back whole is there to be taken again.
            for slot in runs[round].take().unwrap() {
                pool.release(slot).unwrap();
            }
            let again = run::<4>(&mut pool).unwrap();
            assert_eq!(usize::from(again[0].index()), 4 * round);
            for slot in runs.into_iter().flatten().flatten().chain(again) {
                pool.release(slot).unwrap();
            }
        }
    }

    #[test]
    fn a_pool_that_cannot_be_is_refused() {
        let mut life = Life::new(0).unwrap();
        let mut memory = [0; words(4).unwrap()];
        let mut start = |capacity| Pool::<()>::start(&mut life, &mut memory, capacity).map(drop);
        assert_eq!(start(0), Err(OdoError::InvalidRange));
        assert_eq!(start(MOST_SLOTS + 1), Err(OdoError::InvalidRange));
        assert_eq!(start(5), Err(OdoError::CapacityExhausted));
        assert_eq!(start(4), Ok(()));
        let mut memory = [0; words_with_runs(100, 65).unwrap()];
        let mut start = |capacity, longest| {
            Pool::<()>::start_with_runs(&mut life, &mut memory, capacity, longest).map(drop)
        };
        for (capacity, longest) in [(4, 0), (4, 5), (100, LONGEST_RUN + 1)] {
            assert_eq!(start(capacity, longest), Err(OdoError::InvalidRange));
        }
        assert_eq!(start(100, LONGEST_RUN), Ok(()));
        // The memory of a pool without runs is too small for one with them.
        let mut memory = [0; words(4).unwrap()];
        let start = Pool::<()>::start_with_runs(&mut life, &mut memory, 4, 2).map(drop);
        assert_eq!(start, Err(OdoError::CapacityExhausted));
    }

    #[test]
    fn a_start_that_fails_uses_up_no_name() {
        let mut life = Life::new(5).unwrap();
        let mut memory = [0; words(4).unwrap()];
        for (capacity, longest) in [(0, 1), (5, 1), (4, 0), (4, 5), (4, 2)] {
            assert!(
                Pool::<()>::start_with_runs(&mut life, &mut memory, capacity, longest).is_err()
            );
        }
        let mut pool = pool(&mut life, &mut memory, 4);
        let [name, _] = pool.take().unwrap().ticket().to_words();
        assert_eq!(name, 5 << 16);
    }

    #[test]
    fn every_slot_is_handed_out_once_and_then_the_pool_is_exhausted() {
        let mut memory = [u64::MAX; words(SLOTS).unwrap()];
        let mut pool = pool(&mut Life::new(0).unwrap(), &mut memory, 70);
        for index in 0..70 {
            assert_eq!(pool.take().unwrap().index(), index);
        }
        assert_eq!(pool.take().unwrap_err(), OdoError::CapacityExhausted);
    }

    #[test]
    fn a_ticket_ends_when_its_slot_is_given_back() {
        let mut memory = [0; words(4).unwrap()];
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
        let mut memory = [0; words(4).unwrap()];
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
        let (mut m, mut n) = ([0; words(4).unwrap()], [0; words(4).unwrap()]);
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
        let mut memory = [0; words(2).unwrap()];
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
        let mut memory = [0; words(1).unwrap()];
        assert!(Pool::<()>::start(&mut last, &mut memory, 1).is_err());
        let end = Life::new(6).unwrap().0.last().unwrap();
        assert_eq!(Life::new(7).unwrap().name(), Ok(end + 1));
    }
}
