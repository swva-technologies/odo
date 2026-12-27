// SPDX-License-Identifier: MIT
//! The interrupts of a guest's processors.

use odo_core_distributor::{Distributor, Offer};
use odo_types::{OdoError, VcpuId};

use crate::machine::MOST_PROCESSORS;

/// The interrupts a guest has: 32 that belong to each processor, and 32 that they share.
pub(crate) const INTERRUPTS: u32 = 64;
const FIRST_SHARED: u32 = 32;
/// One bank for each processor's own, and one for the rest.
const BANKS: usize = MOST_PROCESSORS + 1;

/// The most offers a processor holds at once: a GIC-400 has four list registers.
const MOST: usize = 4;

/// One processor's half of the interrupt controller, as the kernel keeps it.
///
/// It holds each interrupt once at most, so an interrupt's number names an offer.
pub trait Interface {
    /// How far the guest has got with an interrupt it was offered.
    fn progress(&self, interrupt: u32) -> Progress;
    /// Offers an interrupt.  The monitor is to have its turn as soon as the guest is done
    /// with it.
    fn offer(&mut self, offer: Offer);
    /// Takes back an offer that the guest has not acknowledged.
    fn take_back(&mut self, interrupt: u32);
    /// Whether the virtual timer, which is hardware, holds its interrupt line up.
    ///
    /// Unless this said so, the timer must still end the guest's turn, or its wait, when it
    /// fires: also if it fired just after this was asked.
    fn virtual_timer(&self) -> bool;
}

/// How far a guest has got with an offer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Progress {
    /// It has not acknowledged it.
    Offered,
    /// It has acknowledged it, and not deactivated it.
    Active,
    /// It has deactivated it.
    Done,
}

/// The distributor, and what each processor holds of it.
#[derive(Clone, Debug)]
pub(crate) struct Interrupts {
    pub(crate) distributor: Distributor<BANKS>,
    held: [Held; MOST_PROCESSORS],
}

/// What one processor holds.
#[derive(Clone, Copy, Debug)]
struct Held {
    /// The first `count` are held, in no order.
    offers: [Offer; MOST],
    /// Which of them the guest has acknowledged.
    active: [bool; MOST],
    count: usize,
}

const NOTHING: Offer = Offer {
    interrupt: 0,
    source: VcpuId::new(0),
    priority: 0,
};

impl Interrupts {
    /// The controller after reset.
    pub(crate) fn new(processors: u32) -> Result<Self, OdoError> {
        let nothing = Held {
            offers: [NOTHING; MOST],
            active: [false; MOST],
            count: 0,
        };
        Ok(Self {
            distributor: Distributor::new(processors, INTERRUPTS)?,
            held: [nothing; MOST_PROCESSORS],
        })
    }

    /// Records what processor `cpu` has done with its offers since the last time.  Then it
    /// receives what others sent it: that is not what it acknowledged before.
    pub(crate) fn observe(
        &mut self,
        cpu: VcpuId,
        interface: &impl Interface,
    ) -> Result<(), OdoError> {
        let held = self
            .held
            .get_mut(place(cpu))
            .ok_or(OdoError::InvalidRange)?;
        // From the last, because the last takes the place of one that goes.
        for i in (0..held.count).rev() {
            let (Some(offer), Some(active)) = (held.offers.get(i), held.active.get_mut(i)) else {
                continue;
            };
            let progress = interface.progress(offer.interrupt);
            if progress != Progress::Offered && !*active {
                self.distributor
                    .acknowledged(cpu, offer.interrupt, offer.source)?;
                *active = true;
            }
            if progress == Progress::Done {
                self.distributor.deactivated(cpu, offer.interrupt)?;
                held.forget(i);
            }
        }
        self.distributor.receive(cpu)
    }

    /// Makes a processor's offers what the distributor says they are to be: takes back
    /// those that no longer stand, then offers what is most urgent.
    pub(crate) fn offer(
        &mut self,
        cpu: VcpuId,
        interface: &mut impl Interface,
    ) -> Result<(), OdoError> {
        let mut held = *self.held.get(place(cpu)).ok_or(OdoError::InvalidRange)?;
        for i in (0..held.count).rev() {
            if let (Some(offer), Some(false)) = (held.offers.get(i), held.active.get(i)) {
                if self.distributor.takes_back(cpu, offer)? {
                    interface.take_back(offer.interrupt);
                    held.forget(i);
                }
            }
        }
        // What comes next is never more urgent than what came before, so each place is given
        // away once at most.
        for _ in 0..2 * MOST {
            let Some(next) = self.next(cpu, &held)? else {
                break;
            };
            if held.count == MOST {
                let Some(i) = held.less_urgent_than(next) else {
                    break;
                };
                if let Some(offer) = held.offers.get(i) {
                    interface.take_back(offer.interrupt);
                }
                held.forget(i);
            }
            interface.offer(next);
            if let (Some(offer), Some(active)) = (
                held.offers.get_mut(held.count),
                held.active.get_mut(held.count),
            ) {
                (*offer, *active) = (next, false);
                held.count += 1;
            }
        }
        if let Some(place) = self.held.get_mut(place(cpu)) {
            *place = held;
        }
        Ok(())
    }

    /// Whether [`Self::observe`] and [`Self::offer`] would now change what a processor is
    /// offered, as far as the monitor knows what it holds.
    pub(crate) fn is_due(&self, cpu: VcpuId) -> Result<bool, OdoError> {
        if self.distributor.is_sent(cpu)? {
            return Ok(true);
        }
        let held = self.held.get(place(cpu)).ok_or(OdoError::InvalidRange)?;
        for (offer, active) in held.offers.iter().zip(&held.active).take(held.count) {
            if !active && self.distributor.takes_back(cpu, offer)? {
                return Ok(true);
            }
        }
        Ok(self
            .next(cpu, held)?
            .is_some_and(|next| held.count < MOST || held.less_urgent_than(next).is_some()))
    }

    /// What a processor that holds this is to be offered next.  An interrupt that it shares
    /// with another processor waits until that one no longer holds it.
    fn next(&self, cpu: VcpuId, held: &Held) -> Result<Option<Offer>, OdoError> {
        let mut all = [NOTHING; MOST * MOST_PROCESSORS];
        let own = held.offers.iter().take(held.count);
        let others = self
            .held
            .iter()
            .enumerate()
            .filter(|(other, _)| *other != place(cpu))
            .flat_map(|(_, held)| held.offers.iter().take(held.count))
            .filter(|offer| offer.interrupt >= FIRST_SHARED);
        let mut count = 0;
        for (to, offer) in all.iter_mut().zip(own.chain(others)) {
            *to = *offer;
            count += 1;
        }
        self.distributor
            .next_offer(cpu, all.get(..count).unwrap_or(&[]))
    }
}

impl Held {
    /// Where the least urgent offer is that the guest has not acknowledged, if it is less
    /// urgent than this one.
    fn less_urgent_than(&self, next: Offer) -> Option<usize> {
        (0..)
            .zip(self.offers.iter().zip(&self.active))
            .take(self.count)
            .filter(|(_, (offer, active))| !**active && offer.priority > next.priority)
            .max_by_key(|(_, (offer, _))| offer.priority)
            .map(|(i, _)| i)
    }

    /// Forgets the offer at place `i`.
    fn forget(&mut self, i: usize) {
        if let Some(last) = self.count.checked_sub(1) {
            self.offers.swap(i, last);
            self.active.swap(i, last);
            self.count = last;
        }
    }
}

/// Where a processor's own things are in an array.  A number that is too large is no place.
pub(crate) fn place(cpu: VcpuId) -> usize {
    usize::try_from(cpu.raw()).unwrap_or(usize::MAX)
}
