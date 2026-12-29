// SPDX-License-Identifier: MIT
//! What a guest finds, for all that make it so.

use odo_core_device_tree::Devices;
use odo_core_manifest::Plan;
use odo_types::{LinkAddress, OdoError};

/// What an access to an address where nothing is does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unclaimed {
    /// The guest takes an external abort, as on hardware.
    Abort,
    /// The guest stops.
    Stop,
}

/// A guest's board: its processors, its RAM and its devices.  [`start::prepare`] describes it to
/// the guest and [`Machine::new`] makes it, so both must be given the same one.
///
/// [`start::prepare`]: crate::start::prepare
/// [`Machine::new`]: crate::Machine::new
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Board {
    /// The size of its RAM in bytes.
    pub ram: u64,
    /// How many processors it has.
    pub processors: u32,
    /// Whether it has the development console.
    pub console: bool,
    /// Its virtio devices.  Their pools are the start of its RAM.
    pub devices: Devices,
    /// The address of its network device, if it has one.  The switch must know it by the same.
    pub address: LinkAddress,
    /// The machine's place in the manifest, which gives the number that its sockets have.
    pub number: u32,
    /// What an access to an address where nothing is does.
    pub unclaimed: Unclaimed,
    /// Whether the guest is started again when it ends by itself, unless it switched itself off.
    pub restarts: bool,
}

impl Board {
    /// The board of the machine at place `number` of a manifest that was accepted.  `Odo.Spec.GuestPlan.board_valid`
    /// says that it is one that a guest can have.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] for more processors than a number of 32 bits, which no such
    /// machine has.
    pub fn of(number: u32, plan: &Plan) -> Result<Self, OdoError> {
        let address = plan.address.to_le_bytes();
        let address = address.first_chunk().ok_or(OdoError::InvalidRange)?;
        Ok(Self {
            ram: plan.ram,
            processors: u32::try_from(plan.processors).map_err(|_| OdoError::InvalidRange)?,
            console: plan.console,
            devices: Devices {
                disk: plan.disk,
                network: plan.address != 0,
                terminal: plan.terminal,
                entropy: plan.entropy,
                socket: plan.sockets,
                window: plan.window,
                hears: plan.hears,
                common: plan.common,
                variables: plan.variables,
            },
            address: LinkAddress::new(*address),
            number,
            unclaimed: if plan.ends {
                Unclaimed::Stop
            } else {
                Unclaimed::Abort
            },
            restarts: plan.restarts,
        })
    }
}
