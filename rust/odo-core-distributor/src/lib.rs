// SPDX-License-Identifier: MIT
//! Rust face of the proved core of the interrupt distributor,
//! `Odo.Core.Distributor`.
//!
//! A guest's interrupt controller is a `GICv2`.  [`Distributor`] is the half of it
//! that every processor shares: which interrupts are enabled, pending and active,
//! how urgent each is and where it goes.  It also says which interrupt a processor
//! is to be offered next, as an [`Offer`], and which offer is to be taken back; the
//! other half, which shows offers to the guest, is hardware.  Interrupts are kept 32 to a bank of
//! words, in an array whose size the caller fixes, so an access changes one word.
//!
//! `Odo.Refinement.Distributor` states the calls each function here makes, as
//! `readAt`, `writeAt`, `lineTo`, `receive`, `acknowledge` and `deactivate`, and proves that
//! they do what `Odo.Spec.Distributor` says.  `Odo/Delivery/Refinement.lean` does the same
//! for offers, as `offerNext` and `staleAt`, and `Odo.Spec.Delivery`.
//! `odo-core-image` replays whole runs of accesses, events and offers through this
//! face.

#![no_std]

use odo_core_decode::Width;
use odo_types::{OdoError, VcpuId};
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// How many interrupts a bank holds.
const TO_A_BANK: u32 = 32;

/// What `GICD_IIDR` reads: revision 0 of variant 0, by Arm.
const IMPLEMENTER: u64 = 0x43b;

/// The words of a bank.  The core's own description says what each holds.
type Bank = [u64; 13];

/// Where a bank keeps who is latched pending, whose line is up, who is active,
/// who is edge-triggered, the first of how urgent each is, the first of who sent what, and
/// the first of who sent what that has not arrived.
const LATCH: usize = 1;
const LINE: usize = 2;
const ACTIVE: usize = 3;
const EDGE: usize = 4;
const PRIORITIES: usize = 5;
const SENDERS: usize = 9;
const SENT: usize = 11;

/// No interrupt, as the core writes it.
const NOTHING: u64 = u64::MAX;

/// An interrupt that a processor is offered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offer {
    /// The interrupt.
    pub interrupt: u32,
    /// Who sent it, if it is below 16; processor 0 for the rest.
    pub source: VcpuId,
    /// How urgent it is: 0 is the most.
    pub priority: u8,
}

/// The interrupt distributor of one guest, in `BANKS` banks of 32 interrupts: one
/// for each processor's own 32, and one for each 32 that they share.
#[derive(Clone, Debug)]
pub struct Distributor<const BANKS: usize> {
    banks: [Bank; BANKS],
    enabled: bool,
    processors: u64,
    blocks: u64,
}

impl<const BANKS: usize> Distributor<BANKS> {
    /// The most processors a `GICv2` serves.
    pub const MOST_PROCESSORS: u32 = 8;

    /// The most interrupts it has.
    pub const MOST_INTERRUPTS: u32 = 1024;

    /// The distributor after reset.  `interrupts` counts the 32 that each
    /// processor has to itself.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] unless there are 1 to [`Self::MOST_PROCESSORS`]
    /// processors, `interrupts` is a multiple of 32 from 32 to
    /// [`Self::MOST_INTERRUPTS`], and `BANKS` has room for them.
    pub fn new(processors: u32, interrupts: u32) -> Result<Self, OdoError> {
        let blocks = interrupts / TO_A_BANK;
        if !(1..=Self::MOST_PROCESSORS).contains(&processors)
            || !(TO_A_BANK..=Self::MOST_INTERRUPTS).contains(&interrupts)
            || !interrupts.is_multiple_of(TO_A_BANK)
        {
            return Err(OdoError::InvalidRange);
        }
        let mut banks = [[0; 13]; BANKS];
        let needed =
            usize::try_from(processors + blocks - 1).map_err(|_| OdoError::InvalidRange)?;
        let own = usize::try_from(processors).map_err(|_| OdoError::InvalidRange)?;
        // The interrupts one processor sends another are always enabled, and
        // edge-triggered.
        for [enabled, _, _, _, edge, ..] in banks
            .get_mut(..needed)
            .and_then(|banks| banks.get_mut(..own))
            .ok_or(OdoError::InvalidRange)?
        {
            *enabled = 0xffff;
            *edge = 0xffff;
        }
        Ok(Self {
            banks,
            enabled: false,
            processors: processors.into(),
            blocks: blocks.into(),
        })
    }

    /// What processor `cpu` reads.  A reserved access reads 0.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn read(&self, cpu: VcpuId, offset: Untrusted<u64>, width: Width) -> Result<u64, OdoError> {
        let cpu = self.processor(cpu)?;
        let code = linked::odo_core_distributor_register(open(offset), bytes(width));
        let [kind, _, block, word, ..] = code.to_le_bytes();
        Ok(match kind {
            1 => self.enabled.into(),
            2 => linked::odo_core_distributor_type(self.blocks, self.processors),
            3 => IMPLEMENTER,
            _ => match self.bank(cpu, block.into()) {
                None => 0,
                Some([_, latch, line, _, edge, _, _, _, _, first, second, ..]) if kind == 5 => {
                    linked::odo_core_distributor_pending(
                        block.into(),
                        *latch,
                        *line,
                        *edge,
                        *first,
                        *second,
                    )
                }
                Some(bank) => {
                    let word = bank.get(usize::from(word)).copied().unwrap_or(0);
                    linked::odo_core_distributor_read(code, word, cpu, self.processors)
                }
            },
        })
    }

    /// Processor `cpu` writes.  A reserved access changes nothing.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn write(
        &mut self,
        cpu: VcpuId,
        offset: Untrusted<u64>,
        width: Width,
        value: Untrusted<u64>,
    ) -> Result<(), OdoError> {
        let cpu = self.processor(cpu)?;
        let value = open(value);
        let code = linked::odo_core_distributor_register(open(offset), bytes(width));
        let [kind, _, block, word, ..] = code.to_le_bytes();
        match kind {
            0 => {}
            1 => self.enabled = value % 2 == 1,
            10 => self.send(cpu, value),
            _ => {
                let processors = self.processors;
                if let Some(word) = self
                    .bank_mut(cpu, block.into())
                    .and_then(|bank| bank.get_mut(usize::from(word)))
                {
                    *word = linked::odo_core_distributor_write(code, *word, value, processors);
                }
            }
        }
        Ok(())
    }

    /// Processor `cpu` writes `value` to the register that interrupts other
    /// processors.  They are to [`receive`](Self::receive) it.
    fn send(&mut self, cpu: u64, value: u64) {
        let interrupt = value % 16;
        let recipients = linked::odo_core_distributor_recipients(value, cpu, self.processors);
        for recipient in 0..self.processors {
            if recipients >> recipient & 1 == 1 {
                self.put_sender(SENT, recipient, interrupt, cpu, 1);
            }
        }
    }

    /// Processor `cpu` receives the interrupts that others sent it: from now on they are
    /// pending.  Its acknowledgements up to now must have been reported before, or one that
    /// was sent since could be taken for one that it has acknowledged.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn receive(&mut self, cpu: VcpuId) -> Result<(), OdoError> {
        let cpu = self.processor(cpu)?;
        if let Some([.., first, second, sent_first, sent_second]) = self.bank_mut(cpu, 0) {
            *first = linked::odo_core_distributor_received(*first, *sent_first);
            *second = linked::odo_core_distributor_received(*second, *sent_second);
            (*sent_first, *sent_second) = (0, 0);
        }
        Ok(())
    }

    /// Whether something was sent to processor `cpu` that it has not received.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn is_sent(&self, cpu: VcpuId) -> Result<bool, OdoError> {
        let cpu = self.processor(cpu)?;
        Ok(self
            .bank(cpu, 0)
            .is_some_and(|bank| bank[SENT] != 0 || bank[SENT + 1] != 0))
    }

    /// Records in the words of processor `cpu`'s bank from `first`, which is [`SENDERS`] or
    /// [`SENT`], whether `sender` sent it `interrupt`, which is below 16.
    fn put_sender(&mut self, first: usize, cpu: u64, interrupt: u64, sender: u64, sent: u64) {
        let word = if interrupt < 8 { first } else { first + 1 };
        if let Some(word) = self.bank_mut(cpu, 0).and_then(|bank| bank.get_mut(word)) {
            *word = linked::odo_core_distributor_put(*word, 8 * (interrupt % 8) + sender, sent);
        }
    }

    /// A device moves the line of an interrupt; `cpu` says whose, if it is one of
    /// the 32 that each processor has to itself.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor or interrupt.
    pub fn set_line(&mut self, cpu: VcpuId, interrupt: u32, level: bool) -> Result<(), OdoError> {
        let (_, bank, i) = self.interrupt(cpu, interrupt)?;
        bank[LATCH] = linked::odo_core_distributor_risen(
            bank[LATCH],
            bank[LINE],
            bank[EDGE],
            i,
            level.into(),
        );
        bank[LINE] = linked::odo_core_distributor_put(bank[LINE], i, level.into());
        Ok(())
    }

    /// Processor `cpu` acknowledged an interrupt, which `source` sent if it is
    /// below 16: it is active, and no longer latched.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor or interrupt.
    pub fn acknowledged(
        &mut self,
        cpu: VcpuId,
        interrupt: u32,
        source: VcpuId,
    ) -> Result<(), OdoError> {
        let (cpu, bank, i) = self.interrupt(cpu, interrupt)?;
        bank[ACTIVE] = linked::odo_core_distributor_put(bank[ACTIVE], i, 1);
        bank[LATCH] = linked::odo_core_distributor_put(bank[LATCH], i, 0);
        if interrupt < 16 && source.raw() < Self::MOST_PROCESSORS {
            self.put_sender(SENDERS, cpu, i, source.raw().into(), 0);
        }
        Ok(())
    }

    /// Processor `cpu` deactivated an interrupt.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor or interrupt.
    pub fn deactivated(&mut self, cpu: VcpuId, interrupt: u32) -> Result<(), OdoError> {
        let (_, bank, i) = self.interrupt(cpu, interrupt)?;
        bank[ACTIVE] = linked::odo_core_distributor_put(bank[ACTIVE], i, 0);
        Ok(())
    }

    /// What processor `cpu` is to be offered next, if anything: the most urgent
    /// interrupt that is not among those held, the lowest number among equals.
    /// It holds an offer until it deactivates the interrupt or the offer is
    /// taken back.  `held` is what it holds, and what other processors hold of the
    /// interrupts that they share.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn next_offer(&self, cpu: VcpuId, held: &[Offer]) -> Result<Option<Offer>, OdoError> {
        let cpu = self.processor(cpu)?;
        let mut best = NOTHING;
        for block in 0..self.blocks {
            let Some(bank) = self.bank(cpu, block) else {
                continue;
            };
            let forwarded = self.forwarded(cpu, block, bank);
            if forwarded == 0 {
                continue;
            }
            let mut holding = 0;
            for offer in held {
                if u64::from(offer.interrupt / TO_A_BANK) == block {
                    let i = u64::from(offer.interrupt % TO_A_BANK);
                    holding = linked::odo_core_distributor_put(holding, i, 1);
                }
            }
            let first = block * u64::from(TO_A_BANK);
            for (first, priorities) in (first..).step_by(8).zip(&bank[PRIORITIES..SENDERS]) {
                best = linked::odo_core_distributor_urgent(
                    forwarded,
                    holding,
                    *priorities,
                    first,
                    best,
                );
            }
        }
        if best == NOTHING {
            return Ok(None);
        }
        let interrupt = best % 1024;
        let source = if interrupt < 16 {
            let word = if interrupt < 8 { SENDERS } else { SENDERS + 1 };
            let senders = self.bank(cpu, 0).and_then(|bank| bank.get(word).copied());
            let senders = senders.unwrap_or(0);
            linked::odo_core_distributor_sender(senders, interrupt, self.processors)
        } else {
            0
        };
        Ok(Some(Offer {
            interrupt: u32::try_from(interrupt).map_err(|_| OdoError::InvalidRange)?,
            source: VcpuId::new(u32::try_from(source).map_err(|_| OdoError::InvalidRange)?),
            priority: u8::try_from(best / 1024).map_err(|_| OdoError::InvalidRange)?,
        }))
    }

    /// Whether an offer that processor `cpu` holds and has not acknowledged must be
    /// taken back, because it would no longer be made.  A line that dropped is the
    /// usual reason.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn takes_back(&self, cpu: VcpuId, offer: &Offer) -> Result<bool, OdoError> {
        let cpu = self.processor(cpu)?;
        let block = u64::from(offer.interrupt / TO_A_BANK);
        let Some(bank) = self.bank(cpu, block) else {
            return Ok(true);
        };
        let [_, _, _, _, _, p0, p1, p2, p3, s0, s1, s2, s3] = *bank;
        let (priorities, senders) = match offer.interrupt % TO_A_BANK / 8 {
            0 => (p0, s0),
            1 => (p1, s1),
            2 => (p2, s2),
            _ => (p3, s3),
        };
        Ok(linked::odo_core_distributor_stale(
            offer.interrupt.into(),
            offer.source.raw().into(),
            offer.priority.into(),
            self.forwarded(cpu, block, bank),
            priorities,
            senders,
        ) == 1)
    }

    /// Which interrupts of a block, whose bank is `bank`, go to processor `cpu` now.
    fn forwarded(&self, cpu: u64, block: u64, bank: &Bank) -> u64 {
        let [enabled, latch, line, active, edge, _, _, _, _, t0, t1, t2, t3] = *bank;
        if !self.enabled || enabled == 0 {
            return 0;
        }
        let pending = linked::odo_core_distributor_pending(block, latch, line, edge, t0, t1);
        linked::odo_core_distributor_forwarded(
            block,
            pending,
            enabled,
            active,
            t0,
            t1,
            t2,
            t3,
            cpu,
            self.processors,
        )
    }

    /// A processor that exists.
    fn processor(&self, cpu: VcpuId) -> Result<u64, OdoError> {
        let cpu = u64::from(cpu.raw());
        if cpu < self.processors {
            Ok(cpu)
        } else {
            Err(OdoError::InvalidRange)
        }
    }

    /// Where the bank is that holds `cpu`'s copy of a block of 32 interrupts, if
    /// there is such a block.  The processors' own come first.
    fn place(&self, cpu: u64, block: u64) -> Option<usize> {
        if block >= self.blocks {
            return None;
        }
        usize::try_from(match block {
            0 => cpu,
            _ => self.processors + block - 1,
        })
        .ok()
    }

    /// The bank there.
    fn bank(&self, cpu: u64, block: u64) -> Option<&Bank> {
        self.banks.get(self.place(cpu, block)?)
    }

    /// The bank there, to change.
    fn bank_mut(&mut self, cpu: u64, block: u64) -> Option<&mut Bank> {
        let place = self.place(cpu, block)?;
        self.banks.get_mut(place)
    }

    /// The processor, the bank of an interrupt and its place there.
    fn interrupt(
        &mut self,
        cpu: VcpuId,
        interrupt: u32,
    ) -> Result<(u64, &mut Bank, u64), OdoError> {
        let cpu = self.processor(cpu)?;
        let bank = self
            .bank_mut(cpu, u64::from(interrupt / TO_A_BANK))
            .ok_or(OdoError::InvalidRange)?;
        Ok((cpu, bank, u64::from(interrupt % TO_A_BANK)))
    }
}

/// How many bytes an access moves.
#[inline]
fn bytes(width: Width) -> u64 {
    match width {
        Width::Byte => 1,
        Width::Half => 2,
        Width::Word => 4,
        Width::Double => 8,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIRST: VcpuId = VcpuId::new(0);
    const SECOND: VcpuId = VcpuId::new(1);

    /// Two processors and 64 interrupts.
    fn two() -> Distributor<3> {
        Distributor::new(2, 64).unwrap()
    }

    fn read<const N: usize>(d: &Distributor<N>, cpu: VcpuId, offset: u64) -> u64 {
        d.read(cpu, Untrusted::new(offset), Width::Word).unwrap()
    }

    fn write<const N: usize>(d: &mut Distributor<N>, cpu: VcpuId, offset: u64, value: u64) {
        d.write(
            cpu,
            Untrusted::new(offset),
            Width::Word,
            Untrusted::new(value),
        )
        .unwrap();
    }

    #[test]
    fn sizes_that_do_not_fit_are_refused() {
        assert!(Distributor::<3>::new(2, 96).is_err());
        assert!(Distributor::<1>::new(2, 32).is_err());
        assert!(Distributor::<0>::new(1, 32).is_err());
        assert!(Distributor::<64>::new(0, 64).is_err());
        assert!(Distributor::<64>::new(9, 64).is_err());
        assert!(Distributor::<64>::new(1, 0).is_err());
        assert!(Distributor::<64>::new(1, 33).is_err());
        assert!(Distributor::<64>::new(1, 1056).is_err());
        assert!(Distributor::<39>::new(8, 1024).is_ok());
    }

    #[test]
    fn a_device_interrupt_is_pending_until_acknowledged() {
        let mut d = two();
        write(&mut d, FIRST, 0x104, 1 << 8);
        assert_eq!(read(&d, SECOND, 0x184), 1 << 8);
        // Level-sensitive: pending while its line is up.
        d.set_line(FIRST, 40, true).unwrap();
        assert_eq!(read(&d, SECOND, 0x204), 1 << 8);
        d.acknowledged(FIRST, 40, FIRST).unwrap();
        assert_eq!(
            (read(&d, FIRST, 0x204), read(&d, FIRST, 0x304)),
            (1 << 8, 1 << 8)
        );
        d.set_line(FIRST, 40, false).unwrap();
        d.deactivated(FIRST, 40).unwrap();
        assert_eq!((read(&d, FIRST, 0x204), read(&d, FIRST, 0x304)), (0, 0));
        // Edge-triggered: pending until it is acknowledged.
        write(&mut d, FIRST, 0xc08, 2 << 16);
        d.set_line(FIRST, 40, true).unwrap();
        d.set_line(FIRST, 40, false).unwrap();
        assert_eq!(read(&d, FIRST, 0x204), 1 << 8);
        d.acknowledged(SECOND, 40, FIRST).unwrap();
        assert_eq!(read(&d, FIRST, 0x204), 0);
    }

    #[test]
    fn a_processor_interrupts_another() {
        let mut d = two();
        // Interrupt 3, to everyone but the sender.
        write(&mut d, FIRST, 0xf00, 1 << 24 | 3);
        assert_eq!(read(&d, SECOND, 0x200), 0);
        assert_eq!(
            [FIRST, SECOND].map(|cpu| d.is_sent(cpu)),
            [Ok(false), Ok(true)]
        );
        d.receive(SECOND).unwrap();
        assert_eq!(d.is_sent(SECOND), Ok(false));
        assert_eq!(
            (read(&d, FIRST, 0x200), read(&d, SECOND, 0x200)),
            (0, 1 << 3)
        );
        assert_eq!(read(&d, SECOND, 0xf20), 1 << 24);
        // One that is sent after the second acknowledged, and before that is reported.
        write(&mut d, FIRST, 0xf00, 1 << 24 | 3);
        d.acknowledged(SECOND, 3, FIRST).unwrap();
        assert_eq!(read(&d, SECOND, 0x200), 0);
        d.receive(SECOND).unwrap();
        assert_eq!(read(&d, SECOND, 0x200), 1 << 3);
    }

    #[test]
    fn the_most_urgent_is_offered_and_a_dropped_line_withdraws_it() {
        let mut d = two();
        write(&mut d, FIRST, 0, 1);
        // Interrupts 40 and 41, both to the second processor, and 41 the more urgent.
        write(&mut d, FIRST, 0x104, 3 << 8);
        write(&mut d, FIRST, 0x828, 0x0202);
        write(&mut d, FIRST, 0x428, 0x40_80);
        d.set_line(FIRST, 40, true).unwrap();
        d.set_line(FIRST, 41, true).unwrap();
        assert_eq!(d.next_offer(FIRST, &[]), Ok(None));
        let first = d.next_offer(SECOND, &[]).unwrap().unwrap();
        assert_eq!((first.interrupt, first.priority), (41, 0x40));
        let second = d.next_offer(SECOND, &[first]).unwrap().unwrap();
        assert_eq!((second.interrupt, second.priority), (40, 0x80));
        assert_eq!(d.next_offer(SECOND, &[first, second]), Ok(None));
        assert_eq!(d.takes_back(SECOND, &first), Ok(false));
        d.set_line(FIRST, 41, false).unwrap();
        assert_eq!(d.takes_back(SECOND, &first), Ok(true));
        assert_eq!(d.takes_back(SECOND, &second), Ok(false));
    }

    #[test]
    fn senders_of_one_interrupt_are_offered_one_at_a_time() {
        let mut d = two();
        write(&mut d, FIRST, 0, 1);
        write(&mut d, FIRST, 0xf00, 2 << 16 | 9);
        write(&mut d, SECOND, 0xf00, 2 << 16 | 9);
        assert_eq!(d.next_offer(SECOND, &[]), Ok(None));
        d.receive(SECOND).unwrap();
        for sender in [FIRST, SECOND] {
            let offer = d.next_offer(SECOND, &[]).unwrap().unwrap();
            assert_eq!((offer.interrupt, offer.source), (9, sender));
            d.acknowledged(SECOND, 9, sender).unwrap();
            assert_eq!(d.next_offer(SECOND, &[]), Ok(None));
            d.deactivated(SECOND, 9).unwrap();
        }
        assert_eq!(d.next_offer(SECOND, &[]), Ok(None));
    }

    #[test]
    fn who_and_what_is_not_there_is_refused() {
        let mut d = two();
        let other = VcpuId::new(2);
        assert!(d.read(other, Untrusted::new(0), Width::Word).is_err());
        assert!(d
            .write(other, Untrusted::new(0), Width::Word, Untrusted::new(1))
            .is_err());
        assert!(d.set_line(FIRST, 64, true).is_err());
        assert!(d.acknowledged(other, 40, FIRST).is_err());
        assert!(d.deactivated(FIRST, u32::MAX).is_err());
        assert!(d.receive(other).is_err() && d.is_sent(other).is_err());
        assert!(d.next_offer(other, &[]).is_err());
        let offer = Offer {
            interrupt: 64,
            source: FIRST,
            priority: 0,
        };
        assert!(d.takes_back(other, &offer).is_err());
        assert_eq!(d.takes_back(FIRST, &offer), Ok(true));
    }
}
