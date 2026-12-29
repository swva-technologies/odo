// SPDX-License-Identifier: MIT
//! What the manifests in the bench's bundle say, as the bench needs it.
//!
//! On Odo the initialiser hands out what the manifest describes, and the programs that it names
//! serve the guests.  Here the bench is all of those programs.  It takes from the manifest what
//! differs between guests, and stops if it asks for more than the bench can do: each guest's RAM
//! must be one range within what the bench has for it, and its processors must follow each other.

use odo_core_bundle::{Bundle, Kind};
use odo_core_extent::{Extent, Extents};
use odo_core_manifest::{Disk, Image, Manifest, Plan, Table};
use odo_monitor::start::{File, Images};
use odo_monitor::Board;
use odo_switch::Port;
use odo_types::LinkAddress;

use crate::hardware::{stop, MOST_GUESTS};

/// The RAM that guests may have.
const RAM: core::ops::Range<u64> = 0x5000_0000..0x7000_0000;
/// Guests' RAM is mapped in blocks of this size.
const BLOCK: u64 = 0x20_0000;

/// The most parts of the disk that one of a guest's has.
pub(crate) const PARTS: usize = 4;

/// The window of a guest.
#[derive(Clone, Copy)]
pub(crate) struct Look {
    pub(crate) name: [u8; 16],
    pub(crate) color: u32,
    pub(crate) width: u64,
    pub(crate) height: u64,
    pub(crate) slots: u64,
    pub(crate) hears: bool,
    /// Where its pictures are kept, and how many bytes there are for them.
    pub(crate) pictures: (u64, u64),
}

/// A guest of a run.
#[derive(Clone, Copy)]
pub(crate) struct Described {
    pub(crate) board: Board,
    pub(crate) plan: Plan,
    /// Where its RAM is.
    pub(crate) ram: u64,
    /// The machine's processor that is its first.  The others follow.
    pub(crate) first: u32,
    pub(crate) window: Option<Look>,
    /// The parts of the disk that its own is made of.
    pub(crate) parts: Extents<PARTS>,
    /// And those that the one for its firmware's variables is.
    pub(crate) variables: Extents<PARTS>,
    /// Its place on the switch, if it has a network device.
    pub(crate) port: Option<Port>,
    /// The guests that its sockets reach, a bit for each.
    pub(crate) peers: u64,
}

/// The guests of a run, which run at the same time.
pub(crate) type Run = [Option<Described>; MOST_GUESTS];

/// How many sectors the disk of a run has, of which its guests have parts: 0 without one.
fn sectors(manifest: &Manifest<'_>) -> u64 {
    if manifest.rows(Table::Disks) > 1 {
        stop(format_args!("bench: more than one disk"));
    }
    manifest
        .row(Table::Disks, 0)
        .map_or(0, |[_, sectors]| sectors)
}

/// The files that QEMU put in memory.
#[derive(Clone, Copy)]
pub(crate) struct Files(Bundle<'static>);

impl Files {
    /// Reads the bundle at the start of this memory.
    pub(crate) fn new(memory: &'static [u8]) -> Self {
        let Ok(bundle) = Bundle::new(memory) else {
            stop(format_args!("bench: no bundle"));
        };
        Self(bundle)
    }

    /// The runs, one for each manifest.
    pub(crate) fn runs(&self) -> impl Iterator<Item = Run> {
        self.manifests().map(|manifest| run(&manifest))
    }

    /// How many sectors the disk of each run has.
    pub(crate) fn disks(&self) -> impl Iterator<Item = u64> {
        self.manifests().map(|manifest| sectors(&manifest))
    }

    fn manifests(&self) -> impl Iterator<Item = Manifest<'static>> {
        let manifests = self.0.items().filter(|item| item.kind == Kind::Manifest);
        manifests.map(|item| match Manifest::new(item.contents) {
            Ok(manifest) => manifest,
            Err(why) => stop(format_args!("bench: the manifest is refused: {why:?}")),
        })
    }

    /// What a guest starts from.
    pub(crate) fn images(&self, plan: &Plan) -> Images<'static> {
        let file = |image: Image| {
            let place = usize::try_from(image.item).unwrap_or(usize::MAX);
            let Some(item) = self.0.items().nth(place) else {
                stop(format_args!("bench: the bundle has no item {place}"));
            };
            File {
                content: item.contents,
                hash: image.hash,
            }
        };
        Images {
            kernel: file(plan.kernel),
            initramfs: plan.initramfs.map(file),
            command_line: plan.command_line.map(file),
        }
    }
}

/// The guests that a manifest describes.
fn run(manifest: &Manifest<'_>) -> Run {
    let mut run = [None; MOST_GUESTS];
    let mut taken = 0;
    for machine in 0..manifest.rows(Table::Machines) {
        let guest = guest(manifest, machine);
        let place = usize::try_from(machine).ok();
        let Some(place) = place.and_then(|place| run.get_mut(place)) else {
            stop(format_args!("bench: more than {MOST_GUESTS} guests"));
        };
        for processor in guest.first..guest.first + guest.board.processors {
            if taken & 1_u32 << processor != 0 {
                stop(format_args!(
                    "bench: two guests share processor {processor}"
                ));
            }
            taken |= 1 << processor;
        }
        *place = Some(guest);
    }
    run
}

/// One of them.
fn guest(manifest: &Manifest<'_>, machine: u64) -> Described {
    let described = manifest.plan(machine).zip(u32::try_from(machine).ok());
    let Some((plan, board)) =
        described.and_then(|(plan, number)| Some((plan, Board::of(number, &plan).ok()?)))
    else {
        stop(format_args!("bench: no plan for guest {machine}"));
    };
    Described {
        board,
        plan,
        ram: ram(manifest, machine),
        first: first(manifest, machine),
        window: manifest.window(machine).map(|row| look(manifest, row)),
        parts: parts(manifest, machine, Disk::Own),
        variables: parts(manifest, machine, Disk::Variables),
        port: (plan.address != 0).then(|| Port {
            address: LinkAddress::new(first_bytes(plan.address)),
            flows: manifest.flows(machine),
        }),
        peers: manifest.peers(machine),
    }
}

/// The parts that one of a guest's disks is made of.
fn parts(manifest: &Manifest<'_>, machine: u64, disk: Disk) -> Extents<PARTS> {
    let mut parts = Extents::new();
    for part in manifest.parts(machine, disk) {
        let extent = Extent {
            first: part.first,
            count: part.count,
            access: part.access,
            changes: part.changes,
        };
        if parts.add(extent).is_none() {
            stop(format_args!("bench: guest {machine} has too many parts"));
        }
    }
    parts
}

/// The first bytes of an address on the wire.
fn first_bytes(address: u64) -> [u8; 6] {
    address
        .to_le_bytes()
        .first_chunk()
        .copied()
        .unwrap_or_default()
}

/// Where a guest's RAM is.
fn ram(manifest: &Manifest<'_>, machine: u64) -> u64 {
    let mut first = None;
    let mut whole = true;
    let size = manifest.memory(machine, |part| {
        let start = *first.get_or_insert(part.base);
        whole &= part.base == start + part.offset;
    });
    let (Some(start), Some(size), true) = (first, size, whole) else {
        stop(format_args!("bench: guest {machine}'s RAM has holes"));
    };
    if start < RAM.start || start + size > RAM.end || !(start | size).is_multiple_of(BLOCK) {
        stop(format_args!("bench: no room for guest {machine}'s RAM"));
    }
    start
}

/// A guest's first processor.
fn first(manifest: &Manifest<'_>, machine: u64) -> u32 {
    let vcpus = (0..manifest.rows(Table::Vcpus)).filter_map(|row| manifest.row(Table::Vcpus, row));
    let mut cores = vcpus
        .filter(|[owner, _]: &[u64; 2]| *owner == machine)
        .filter_map(|[_, core]| u32::try_from(core).ok());
    let first = cores.next();
    let follow = |first| cores.zip(first + 1..).all(|(core, next)| core == next);
    let Some(first) = first.filter(|first| follow(*first)) else {
        stop(format_args!(
            "bench: guest {machine}'s processors do not follow each other"
        ));
    };
    first
}

/// A window by its row.
fn look(manifest: &Manifest<'_>, row: [u64; 9]) -> Look {
    let [_, region, name0, name1, color, width, height, slots, hears] = row;
    let mut name = [0; 16];
    let (low, high) = name.split_at_mut(8);
    low.copy_from_slice(&name0.to_le_bytes());
    high.copy_from_slice(&name1.to_le_bytes());
    let Some([base, length]) = manifest.row(Table::Regions, region) else {
        stop(format_args!("bench: a window has no pictures"));
    };
    Look {
        name,
        color: u32::try_from(color).unwrap_or(0),
        width,
        height,
        slots,
        hears: hears == 1,
        pictures: (base, length),
    }
}
