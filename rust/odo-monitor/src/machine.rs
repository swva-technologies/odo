// SPDX-License-Identifier: MIT
//! One guest's machine, and the answer to each of its exits.

use odo_core_clock::Clock;
use odo_core_decode::{exit, DataAbort, Kind};
use odo_core_device_tree::RAM_BASE;
use odo_core_exception::{deliver, Entry, Interrupted, Reason};
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_power::{Call, Outcome, Processors};
use odo_core_system_register::{classify, Answer, IdRegister};
use odo_core_timer::Timer;
use odo_core_watchdog::Watchdog;
use odo_types::{Ipa, OdoError, Untrusted, VcpuId};

use crate::board::{Board, Unclaimed};
use crate::interrupts::{place, Interface, Interrupts};
use crate::virtio::{self, Backends, Virtio};

/// Where the distributor of the guest's interrupt controller is.
pub const DISTRIBUTOR_BASE: Ipa = Ipa::new(0x0800_0000);

/// Where the guest finds its own half of the interrupt controller.  That half is hardware,
/// so the kernel maps the registers of the processor's virtual interface here.
pub const INTERFACE_BASE: Ipa = Ipa::new(0x0801_0000);

/// Where the development console is, if the guest has one.
pub const CONSOLE_BASE: Ipa = Ipa::new(0x0900_0000);

/// Where the real-time clock is.
pub const CLOCK_BASE: Ipa = Ipa::new(0x0901_0000);

/// Where the watchdog is: a page to set it with, and one to pet it.
pub const WATCHDOG_BASE: Ipa = Ipa::new(0x0902_0000);

/// The size of the distributor.
const DISTRIBUTOR_SIZE: u64 = 0x1000;

/// The slots of the devices on the bus.
const CONSOLE: u32 = 0;
const DISTRIBUTOR: u32 = 1;
const CLOCK: u32 = 2;
const WATCHDOG: u32 = 3;
/// The first virtio device's.  The others follow in the order of [`Virtio::ALL`].
const VIRTIO: u32 = 4;

/// The regions a guest's address space can have: its RAM, the first four devices and those
/// of virtio.
const REGIONS: usize = 13;

/// The interrupts of the virtual and the physical timer, which belong to the processor.
const VIRTUAL_TIMER: u32 = 27;
const PHYSICAL_TIMER: u32 = 30;

/// The watchdog's, which belongs to none.
const WATCHDOG_INTERRUPT: u32 = 41;

/// The most processors a guest can have.
pub const MOST_PROCESSORS: usize = 4;

/// The processor that exited, as the kernel shows it.
///
/// It does not run until the monitor has replied, so every value stays what it is.
pub trait Exited: Interface {
    /// The exit's syndrome (`ESR_EL2`).
    fn syndrome(&self) -> Untrusted<u64>;
    /// For an abort, the guest physical address that was accessed.
    fn accessed(&self) -> Untrusted<Ipa>;
    /// The general-purpose register that the syndrome names, or 0 if that is the zero
    /// register.
    fn operand(&self) -> Untrusted<u64>;
    /// The registers that a call to the hypervisor passes its arguments in.
    fn call(&self) -> Call;
    /// What the guest is given an exception from.
    fn interrupted(&self) -> Interrupted;
    /// The hardware's identification register.
    fn identification(&self, register: IdRegister) -> u64;
    /// The system's count now.
    fn count(&self) -> u64;
    /// The time now, in seconds since the beginning of 1970.  The guest starts from
    /// it and is not told how sure it is.
    fn time(&self) -> u64;
}

/// Where what the guest prints goes.
pub trait Console {
    /// Takes one byte, which the guest chose.
    fn print(&mut self, byte: u8);
}

/// How the guest goes on.
pub enum Reply {
    /// The monitor has done what the instruction asked for.
    Resume {
        /// What to put in the register that the syndrome names, for a load or a read.
        /// Nothing is written if that is the zero register.
        value: Option<u64>,
        /// How many bytes to move the program counter.
        advance: u8,
    },
    /// A call to the hypervisor returns this in `X0`.
    Return(u64),
    /// Hold the processor until an interrupt is pending for it, report that with
    /// [`Machine::woken`], and let its call return 0 in `X0`.
    Hold,
    /// Start another processor, and return 0 in `X0` to this one.  The other is off: it holds
    /// the interrupts it held when it stopped, and everything else in it is as after a reset.
    Start {
        /// The processor.  Its first [`Machine::settle`] comes after [`Machine::arrived`].
        processor: VcpuId,
        /// Its program counter.  It begins at EL1 with its MMU and caches off and every
        /// interrupt masked.
        entry: Ipa,
        /// Its `X0`.
        context: Untrusted<u64>,
    },
    /// The processor stops until another starts it.  It still has its turn whenever
    /// [`Machine::is_due`] says so.
    Stop,
    /// The guest takes an exception.
    Enter(Entry),
    /// The guest does not go on.
    End(End),
}

/// Why a guest does not go on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// It asked to be switched off, or its last processor switched itself off.
    Shutdown,
    /// It asked to be started again.
    Reset,
    /// It accessed an address where nothing is, and [`Unclaimed::Stop`] says to stop it.
    Unclaimed,
    /// The kernel gave the monitor an exit that is the kernel's to answer, or one that
    /// this machine cannot have.
    Unexpected,
    /// It let its watchdog run out.
    Hung,
}

/// What [`Machine::settle`] says of the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Turn {
    /// It goes on.  In so many ticks the processor is to have its turn if nothing else happens before,
    /// for the emulated timer or the watchdog; `None` if nothing will change by itself.
    Goes(Option<u64>),
    /// It does not go on.
    Ends(End),
}

/// The machine of one guest, as its monitor keeps it.
#[derive(Clone, Debug)]
pub struct Machine {
    map: MemoryMap<REGIONS>,
    processors: Processors,
    /// The system's count when the guest began.
    start: u64,
    timers: [Timer; MOST_PROCESSORS],
    interrupts: Interrupts,
    clock: Clock,
    watchdog: Watchdog,
    virtio: [Option<virtio::Registers>; Virtio::ALL.len()],
    unclaimed: Unclaimed,
}

impl Machine {
    /// A machine with this board, before its first instruction.  The first of its processors is
    /// on.  Its disk has so many sectors of 512 bytes, if it has one.  `start` is the system's
    /// count, from which the guest counts.
    ///
    /// # Errors
    ///
    /// Why there is no such RAM, or [`OdoError::InvalidRange`] unless it has 1 to
    /// [`MOST_PROCESSORS`] processors, room for the devices' pools, a window if it hears the
    /// keyboard, and none if its devices have a pool in common.
    pub fn new(board: &Board, sectors: u64, start: u64) -> Result<Self, OdoError> {
        let Board {
            ram,
            processors,
            console,
            devices,
            unclaimed,
            ..
        } = *board;
        let room = RAM_BASE.raw().saturating_add(ram);
        if usize::try_from(processors).is_ok_and(|count| count > MOST_PROCESSORS)
            || devices.pools_end().raw() > room
            || (devices.hears && devices.window == 0)
            || (devices.common != 0 && devices.window != 0)
        {
            return Err(OdoError::InvalidRange);
        }
        let mut map = MemoryMap::new();
        map.add(Use::Device(DISTRIBUTOR), DISTRIBUTOR_BASE, DISTRIBUTOR_SIZE)?;
        if console {
            map.add(Use::Device(CONSOLE), CONSOLE_BASE, odo_core_console::SIZE)?;
        }
        map.add(Use::Device(CLOCK), CLOCK_BASE, odo_core_clock::SIZE)?;
        map.add(
            Use::Device(WATCHDOG),
            WATCHDOG_BASE,
            odo_core_watchdog::SIZE,
        )?;
        let mut virtio = [const { None }; Virtio::ALL.len()];
        for ((slot, device), registers) in (VIRTIO..).zip(Virtio::ALL).zip(&mut virtio) {
            if device.is_in(devices) {
                map.add(Use::Device(slot), device.registers(), virtio::SIZE)?;
                *registers = Some(virtio::Registers::new(device, board, sectors)?);
            }
        }
        map.add(Use::Ram, RAM_BASE, ram)?;
        Ok(Self {
            map,
            processors: Processors::new(processors)?,
            start,
            timers: [Timer::new(start); MOST_PROCESSORS],
            interrupts: Interrupts::new(processors)?,
            clock: Clock::new(),
            watchdog: Watchdog::new(),
            virtio,
            unclaimed,
        })
    }

    /// Answers an exit of processor `cpu`.  [`Machine::settle`] comes before that processor
    /// goes on.
    pub fn answer(
        &mut self,
        cpu: VcpuId,
        from: &impl Exited,
        console: &mut impl Console,
        backends: &mut impl Backends,
    ) -> Reply {
        // The guest may ask what became of its interrupts, or change what is to become of them.
        if self.interrupts.observe(cpu, from).is_err() {
            return Reply::End(End::Unexpected);
        }
        // No VM is debugged from outside yet.
        let exit = exit(from.syndrome(), false);
        match exit.kind {
            Kind::DataAbort(abort) => {
                self.data_abort(cpu, abort, exit.advance, from, console, backends)
            }
            Kind::InstructionAbort => self.refuse(from),
            Kind::HypervisorCall => self.power_call(cpu, from.call()),
            Kind::SystemRegister => self.system_register(cpu, exit.advance, from),
            // The guest is told of no firmware beneath it, and an AArch32 program's
            // coprocessor registers are its kernel's to emulate.
            Kind::SecureMonitorCall | Kind::LegacyRegister | Kind::Unknown => undefined(from),
            Kind::Wait | Kind::FpAccess | Kind::SystemError | Kind::Debug => {
                Reply::End(End::Unexpected)
            }
        }
    }

    /// Offers processor `cpu` the interrupts it is to have now.  The kernel calls this whenever
    /// that processor is about to run or to wait, and with its own interface.
    ///
    /// The guest does not go on if it let its watchdog run out.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if the guest has no such processor.
    pub fn settle(
        &mut self,
        cpu: VcpuId,
        count: u64,
        interface: &mut impl Interface,
    ) -> Result<Turn, OdoError> {
        self.interrupts.observe(cpu, interface)?;
        let guests = self.guests_count(count);
        self.watchdog.pass(guests);
        if self.watchdog.hung() {
            return Ok(Turn::Ends(End::Hung));
        }
        let timer = self.timers.get(place(cpu)).ok_or(OdoError::InvalidRange)?;
        let physical = timer.line(count);
        for (interrupt, level) in [
            (VIRTUAL_TIMER, interface.virtual_timer()),
            (PHYSICAL_TIMER, physical),
            (WATCHDOG_INTERRUPT, self.watchdog.warns()),
        ] {
            self.interrupts
                .distributor
                .set_line(cpu, interrupt, level)?;
        }
        for (device, registers) in Virtio::ALL.into_iter().zip(&self.virtio) {
            if let Some(registers) = registers {
                self.interrupts
                    .distributor
                    .set_line(cpu, device.interrupt(), registers.line())?;
            }
        }
        self.interrupts.offer(cpu, interface)?;
        let timer = if physical { None } else { timer.delay(count) };
        let watchdog = self.watchdog.delay(guests);
        Ok(Turn::Goes(timer.into_iter().chain(watchdog).min()))
    }

    /// What the guest counts when the system counts this.
    const fn guests_count(&self, count: u64) -> u64 {
        count.saturating_sub(self.start)
    }

    /// Whether processor `cpu` is to have its turn: [`Machine::settle`] would change what it is
    /// offered.  The kernel asks this of every other processor after a turn of one, and makes
    /// those that are due leave the guest.
    #[must_use]
    pub fn is_due(&self, cpu: VcpuId) -> bool {
        // A processor that is not there is never due.
        self.interrupts.is_due(cpu).unwrap_or(false)
    }

    /// Processor `cpu` begins, after [`Reply::Start`] named it.
    pub fn arrived(&mut self, cpu: VcpuId) {
        self.processors.arrived(cpu);
    }

    /// Processor `cpu` has an interrupt to take after [`Reply::Hold`].
    pub fn woken(&mut self, cpu: VcpuId) {
        self.processors.woken(cpu);
    }

    /// The guest goes on after it was held, and counts from `start` now, which is as much later as it
    /// was held for.  None of its processors may have run since, and each has its turn next.
    pub fn resumed(&mut self, start: u64) {
        self.start = start;
        for timer in &mut self.timers {
            timer.resumed(start);
        }
    }

    /// A device gave buffers back, and the guest's driver is to be told.
    pub fn answered(&mut self, device: Virtio) {
        if let Some(Some(registers)) = self.virtio.get_mut(device.place()) {
            registers.answered();
        }
    }

    /// The guest's driver broke the rules of one of the device's queues.  The device does
    /// nothing more until the driver resets it.
    pub fn broken(&mut self, device: Virtio) {
        if let Some(Some(registers)) = self.virtio.get_mut(device.place()) {
            registers.broken();
        }
    }

    /// An access to an address that the guest's address space does not map.
    fn data_abort(
        &mut self,
        cpu: VcpuId,
        abort: DataAbort,
        advance: u8,
        from: &impl Exited,
        console: &mut impl Console,
        backends: &mut impl Backends,
    ) -> Reply {
        // A walk of the guest's own tables, an instruction for the caches, or one that moves
        // more than a register: no device takes these.
        let (false, false, Some(access)) =
            (abort.on_guest_walk, abort.cache_maintenance, abort.access)
        else {
            return self.refuse(from);
        };
        match self.map.access(from.accessed(), access.width, abort.write) {
            Ok(place) if place.used_for() == Use::Device(CONSOLE) => {
                let value = if abort.write {
                    if let Some(byte) = odo_core_console::write(place.offset(), from.operand()) {
                        console.print(byte);
                    }
                    None
                } else {
                    Some(access.loaded(odo_core_console::read(place.offset())))
                };
                Reply::Resume { value, advance }
            }
            Ok(place) if place.used_for() == Use::Device(CLOCK) => {
                let value = if abort.write {
                    self.clock
                        .write(place.offset(), from.operand(), from.time());
                    None
                } else {
                    Some(access.loaded(self.clock.read(place.offset(), from.time())))
                };
                Reply::Resume { value, advance }
            }
            Ok(place) if place.used_for() == Use::Device(WATCHDOG) => {
                let now = self.guests_count(from.count());
                // It cannot save itself once it hung.
                self.watchdog.pass(now);
                if self.watchdog.hung() {
                    return Reply::End(End::Hung);
                }
                let value = if abort.write {
                    self.watchdog.write(place.offset(), from.operand(), now);
                    None
                } else {
                    Some(access.loaded(self.watchdog.read(place.offset(), now)))
                };
                Reply::Resume { value, advance }
            }
            Ok(place) if place.used_for() == Use::Device(DISTRIBUTOR) => {
                let offset = Untrusted::new(place.offset());
                let distributor = &mut self.interrupts.distributor;
                let value = if abort.write {
                    distributor
                        .write(cpu, offset, access.width, from.operand())
                        .map(|()| None)
                } else {
                    distributor
                        .read(cpu, offset, access.width)
                        .map(|value| Some(access.loaded(value)))
                };
                match value {
                    Ok(value) => Reply::Resume { value, advance },
                    Err(_) => Reply::End(End::Unexpected),
                }
            }
            Ok(place) => {
                let Use::Device(slot) = place.used_for() else {
                    return self.refuse(from);
                };
                let registers = slot
                    .checked_sub(VIRTIO)
                    .and_then(|slot| usize::try_from(slot).ok())
                    .and_then(|slot| self.virtio.get_mut(slot)?.as_mut());
                let Some(registers) = registers else {
                    return Reply::End(End::Unexpected);
                };
                let value = if abort.write {
                    let (offset, value) = (place.offset(), from.operand());
                    registers.write(&self.map, offset, access.width, value, backends);
                    None
                } else {
                    Some(access.loaded(registers.read(place.offset(), access.width)))
                };
                Reply::Resume { value, advance }
            }
            Err(_) => self.refuse(from),
        }
    }

    /// An access that nothing answers.
    fn refuse(&self, from: &impl Exited) -> Reply {
        match self.unclaimed {
            Unclaimed::Abort => Reply::Enter(deliver(Reason::Abort, from.interrupted())),
            Unclaimed::Stop => Reply::End(End::Unclaimed),
        }
    }

    /// A call to the hypervisor.
    fn power_call(&mut self, cpu: VcpuId, call: Call) -> Reply {
        match self.processors.call(&self.map, cpu, call) {
            Outcome::Answer(value) => Reply::Return(value),
            Outcome::Suspend => Reply::Hold,
            Outcome::Stop => {
                if let Some(timer) = self.timers.get_mut(place(cpu)) {
                    *timer = Timer::new(self.start);
                }
                if self.processors.all_off() {
                    Reply::End(End::Shutdown)
                } else {
                    Reply::Stop
                }
            }
            Outcome::Shutdown => Reply::End(End::Shutdown),
            Outcome::Reset => Reply::End(End::Reset),
            Outcome::Start {
                target,
                entry,
                context,
            } => Reply::Start {
                processor: target,
                entry,
                context,
            },
        }
    }

    /// A trapped system register.
    fn system_register(&mut self, cpu: VcpuId, advance: u8, from: &impl Exited) -> Reply {
        let Some(timer) = self.timers.get_mut(place(cpu)) else {
            return Reply::End(End::Unexpected);
        };
        let access = classify(from.syndrome());
        let value = match access.answer {
            Answer::Undefined => return undefined(from),
            Answer::Zero => 0,
            Answer::Identification(register) => register.view(from.identification(register)),
            Answer::Timer(register) if access.read => timer.read(register, from.count()),
            Answer::Timer(register) => {
                timer.write(register, from.operand(), from.count());
                0
            }
        };
        Reply::Resume {
            value: access.read.then_some(value),
            advance,
        }
    }
}

/// The guest executed what is undefined to it.
fn undefined(from: &impl Exited) -> Reply {
    Reply::Enter(deliver(Reason::Undefined, from.interrupted()))
}
