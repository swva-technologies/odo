// SPDX-License-Identifier: MIT
//! The network device of a guest on the bench, and the switch between the two guests.
//!
//! On Odo the switch is a component of its own that every guest's frames go through, and the
//! guest's monitor or a component beside it serves the device.  Here the processor of the guest
//! that sends puts the frame in the switch, and calls a processor of the guest that is to have it.

use odo_core_memory_map::{MemoryMap, Use};
use odo_monitor::{Machine, Queue, Virtio, QUEUE};
use odo_network::{Frames, LONGEST_FRAME};
use odo_switch::{Inbox, Switch};
use odo_types::Ipa;

use crate::described::Run;
use crate::hardware::{stop, Lock, Window, MOST_GUESTS};
use crate::interrupts;
use crate::queue::{Areas, Pool, SharedRings};
use crate::trace::{Kind, Of};

/// The frames that the switch keeps for a guest.
const PLACES: usize = 64;
/// The most frames moved one way at once.
const AT_ONCE: usize = 8;

/// The switch between the guests that run side by side, and the processor to call when a frame
/// comes for a guest.
struct Between {
    switch: Switch<MOST_GUESTS, PLACES, LONGEST_FRAME>,
    processors: [u32; MOST_GUESTS],
}

/// Whoever takes this may have a guest already, and takes no other lock before it lets go of it.
static BETWEEN: Lock<Option<Between>> = Lock::new(None);

/// Does something with the switch.
fn with<T>(body: impl FnOnce(&mut Between) -> T) -> T {
    let mut taken = BETWEEN.take();
    let Some(between) = taken.as_mut() else {
        stop(format_args!("bench: no switch for a network device"));
    };
    body(between)
}

/// Before a run: a switch between its guests, by their manifest, if all that there can be have a
/// network device, and none otherwise.
pub(crate) fn begin(run: &Run) {
    let mut taken = BETWEEN.take();
    *taken = None;
    let [Some(first), Some(second)] = run else {
        return;
    };
    let Some(ports) = first.port.zip(second.port) else {
        return;
    };
    let Some(switch) = Switch::new(ports.into()) else {
        stop(format_args!("bench: two guests have one address"));
    };
    *taken = Some(Between {
        switch,
        processors: [first.first, second.first],
    });
}

/// The frames that wait for a guest.
struct Waiting<'a>(&'a mut Inbox<PLACES, LONGEST_FRAME>);

impl Frames for Waiting<'_> {
    fn first(&self) -> Option<&[u8]> {
        self.0.first()
    }

    fn pass(&mut self) {
        self.0.pass();
    }
}

/// The device and its driver's queues.
pub(crate) struct Network {
    /// Whose it is.
    guest: usize,
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
    map: MemoryMap<1>,
    serving: Option<(Queues, [Option<Areas>; 2])>,
    /// Whether the guest may have sent something.
    sends: bool,
}

type Queues = odo_network::Network<QUEUE, { QUEUE.div_ceil(64) }>;

impl Network {
    /// The device of a guest that has this pool at `base`.
    pub(crate) fn new(guest: usize, base: Ipa, pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, base, pool.size()).is_err() {
            stop(format_args!("bench: no pool for the network"));
        }
        Self {
            guest,
            pool,
            base,
            map,
            serving: None,
            sends: false,
        }
    }

    /// Moves some frames, and tells the machine what came of it.  Whether more may wait.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> bool {
        let Self {
            guest,
            pool,
            map,
            serving,
            sends,
            ..
        } = self;
        let Some((queues, places)) = serving else {
            return false;
        };
        let of = Of::device(*guest, Virtio::Network);
        let [incoming, outgoing] = [0, 1].map(|queue| {
            let areas = places.get(queue).copied().flatten()?;
            Some(SharedRings {
                pool: *pool,
                areas,
                of: of.queue(queue),
            })
        });
        let [mut taken, mut given] = [1, 0].map(|queue| Pool(*pool, of.queue(queue)));
        let out = |frame: &[u8]| {
            of.bytes(Kind::FRAME, &[], frame);
            with(|between| {
                let receivers = between.switch.send(*guest, frame);
                for (port, processor) in between.processors.iter().enumerate() {
                    if receivers.has(port) {
                        interrupts::call(*processor);
                    }
                }
            });
        };
        let sent = outgoing
            .filter(|_| *sends)
            .map(|mut rings| queues.send(map, &mut rings, &mut taken, out, AT_ONCE));
        // Once the driver broke a rule in one queue, the other is not looked at.
        let whole = !matches!(sent, Some(Err(_)));
        let received = incoming.filter(|_| whole).and_then(|mut rings| {
            with(|between| {
                let mut frames = Waiting(between.switch.inbox(*guest)?);
                Some(queues.receive(map, &mut rings, &mut given, &mut frames, AT_ONCE))
            })
        });
        let (Ok(sent), Ok(received)) = (sent.transpose(), received.transpose()) else {
            *serving = None;
            of.broken(machine, Virtio::Network);
            return false;
        };
        *sends = sent.is_some_and(|sent| sent.more);
        let mut more = false;
        for served in sent.into_iter().chain(received) {
            if served.signal {
                of.answered(machine, Virtio::Network);
            }
            more |= served.more;
        }
        more
    }

    /// The guest's driver starts it.  What came before that is not for this driver.
    pub(crate) fn start(&mut self, features: u64, queues: [Option<Queue>; 2]) {
        with(|between| between.switch.inbox(self.guest).map(Inbox::clear));
        let places = queues.map(|queue| queue.map(|queue| Areas::new(&queue, self.base)));
        let sizes = queues.map(|queue| queue.map(|queue| queue.size));
        self.serving = Queues::start(sizes, features).map(|queues| (queues, places));
        self.sends = true;
    }

    /// There may be frames to send, or room for some that came.
    pub(crate) fn notify(&mut self) {
        self.sends = true;
    }

    /// Lets go of the queues.
    pub(crate) fn release(&mut self) {
        self.serving = None;
        self.sends = false;
    }
}
