// SPDX-License-Identifier: MIT
//! Replays the vectors of the cores whose functions take and return words
//! (`tests/WordVectors.lean`).

use odo_core_decode::{Access, Width};
use odo_core_virtio_device::{block, frame_fits, sent, Block, BlockLimits, Configuration, Sent};
use odo_types::{LinkAddress, Untrusted};

use crate::replay::Failure;

// Crates that nothing else here names, whose linked functions are wanted.
use odo_core_clock as _;
use odo_core_exception as _;
use odo_core_message as _;
use odo_core_system_register as _;

/// The linked functions themselves, which no core's Rust face makes public.  The
/// replays of whole faces reach the ones not called here.
#[allow(unsafe_code, dead_code)]
mod linked {
    include!(env!("ODO_CORE_ALLOWANCE_EXTERN"));
    include!(env!("ODO_CORE_BUNDLE_EXTERN"));
    include!(env!("ODO_CORE_CLOCK_EXTERN"));
    include!(env!("ODO_CORE_DEVICE_TREE_EXTERN"));
    include!(env!("ODO_CORE_DISPLAY_EXTERN"));
    include!(env!("ODO_CORE_DISTRIBUTOR_EXTERN"));
    include!(env!("ODO_CORE_ELF_EXTERN"));
    include!(env!("ODO_CORE_EXCEPTION_EXTERN"));
    include!(env!("ODO_CORE_EXTENT_EXTERN"));
    include!(env!("ODO_CORE_FOCUS_EXTERN"));
    include!(env!("ODO_CORE_KERNEL_IMAGE_EXTERN"));
    include!(env!("ODO_CORE_LIFECYCLE_EXTERN"));
    include!(env!("ODO_CORE_MANIFEST_EXTERN"));
    include!(env!("ODO_CORE_MEMORY_MAP_EXTERN"));
    include!(env!("ODO_CORE_MESSAGE_EXTERN"));
    include!(env!("ODO_CORE_MULTIPLEXER_EXTERN"));
    include!(env!("ODO_CORE_POWER_EXTERN"));
    include!(env!("ODO_CORE_SOCKET_EXTERN"));
    include!(env!("ODO_CORE_SWITCH_EXTERN"));
    include!(env!("ODO_CORE_SYSTEM_REGISTER_EXTERN"));
    include!(env!("ODO_CORE_TIMER_EXTERN"));
    include!(env!("ODO_CORE_VIRTIO_INPUT_EXTERN"));
    include!(env!("ODO_CORE_VIRTIO_TRANSPORT_EXTERN"));
    include!(env!("ODO_CORE_VIRTQUEUE_EXTERN"));
    include!(env!("ODO_CORE_WATCHDOG_EXTERN"));
    include!(env!("ODO_CORE_WINDOWS_EXTERN"));
}

/// The words a vector gives, and zeros; a function ignores those it does not
/// take.
pub(crate) type Inputs = [u64; 14];

/// A core of this kind and what is asked of it.
pub(crate) struct Core {
    /// Its name.
    pub(crate) name: &'static str,
    /// The vectors this build's specification printed.
    vectors: &'static str,
    /// Fewer vectors than this means the generator lost some of its inputs.
    fewest: usize,
    /// Calls one of its functions.
    pub(crate) call: fn(function: u64, inputs: Inputs) -> Option<u64>,
    /// Inputs for its function 1, whose instructions are counted.  Where that is
    /// `accept`, it accepts them.
    #[cfg_attr(not(target_os = "none"), allow(dead_code))]
    pub(crate) accepted: Inputs,
    /// The most instructions that call may cost.
    #[cfg_attr(not(target_os = "none"), allow(dead_code))]
    pub(crate) budget: u64,
}

/// The most instructions a call may cost.  This catches a core compiled badly.
const BUDGET: u64 = 64;

/// The same for a word of a guest's device tree, which has at most 1659 of them and is written
/// once, before the guest starts.
const TREE_BUDGET: u64 = 288;

/// The width of `2 ^ size` bytes.
fn width(size: u64) -> Width {
    match size {
        0 => Width::Byte,
        1 => Width::Half,
        2 => Width::Word,
        _ => Width::Double,
    }
}

/// The load that the words of a vector describe.
fn load(size: u64, signed: u64, wide: u64) -> Access {
    Access {
        width: width(size),
        sign_extend: signed != 0,
        register: 0,
        wide: wide != 0,
        ordered: false,
    }
}

/// Every core of this kind.
pub(crate) const CORES: [Core; 29] = [
    Core {
        name: "console",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/console.vectors")),
        fewest: 5278,
        call: |function, [a, b, ..]| match function {
            0 => Some(
                odo_core_console::write(a, Untrusted::new(b))
                    .map_or(0, |byte| 0x100 | u64::from(byte)),
            ),
            1 => Some(odo_core_console::read(a)),
            _ => None,
        },
        // Reads an identification register.
        accepted: [0xfe4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "load",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/load.vectors")),
        fewest: 3408,
        call: |function, [a, b, c, d, ..]| match function {
            1 => Some(load(a, b, c).loaded(d)),
            _ => None,
        },
        // A signed byte in a 32-bit register.
        accepted: [0, 1, 0, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "elf",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/elf.vectors")),
        fewest: 33595,
        call: |function, [a, b, c, d, e, f, g, ..]| match function {
            0 => Some(linked::odo_core_elf_segments(a, b, c, d, e, f, g)),
            1 => Some(linked::odo_core_elf_accept(a, b, c, d, e, f, g)),
            _ => None,
        },
        accepted: [
            0x1000,
            0x9000,
            0x5_0000_0001,
            0x40,
            0x2000,
            0x800,
            0x1234,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: BUDGET,
    },
    Core {
        name: "bundle",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/bundle.vectors")),
        fewest: 17982,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(linked::odo_core_bundle_items(a, b, c, d, e)),
            1 => Some(linked::odo_core_bundle_accept(a, b, c, d, e, f)),
            _ => None,
        },
        accepted: [0x60, 0x9000, 1, 0x1000, 0x1234, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "message",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/message.vectors")),
        fewest: 66730,
        call: |function, [a, b, c, d, e, ..]| match function {
            0 => Some(linked::odo_core_message_pack(a, b)),
            1 => Some(linked::odo_core_message_kind(a, b, c, d, e)),
            2 => Some(linked::odo_core_message_detail(a)),
            _ => None,
        },
        accepted: [
            4,
            0x104_0000_0001,
            0x900_0000,
            0xffff_ffff,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: BUDGET,
    },
    Core {
        name: "manifest",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/manifest.vectors")),
        fewest: 361_009,
        call: |function, [a, b, c, d, e, f, g, h, i, j, k, l, m, n]| match function {
            0 => Some(linked::odo_core_manifest_domain(a, b, c)),
            1 => Some(linked::odo_core_manifest_share(
                a, b, c, d, e, f, g, h, i, j, k,
            )),
            2 => Some(linked::odo_core_manifest_flow(a, b, c, d)),
            3 => Some(linked::odo_core_manifest_image(a, b)),
            4 => Some(linked::odo_core_manifest_program(a, b, c, d, e, f, g, h, i)),
            5 => Some(linked::odo_core_manifest_machine(a, b, c, d, e, f, g, h, i)),
            6 => Some(linked::odo_core_manifest_vcpu(a, b, c, d, e, f, g)),
            7 => Some(linked::odo_core_manifest_region(a, b, c, d, e, f, g, h)),
            8 => Some(linked::odo_core_manifest_interrupt(a, b, c, d, e, f)),
            9 => Some(linked::odo_core_manifest_channel(a, b, c, d, e, f, g)),
            10 => Some(linked::odo_core_manifest_desktop(a, b, c)),
            11 => Some(linked::odo_core_manifest_window(
                a, b, c, d, e, f, g, h, i, j, k,
            )),
            12 => Some(linked::odo_core_manifest_pictures(
                a, b, c, d, e, f, g, h, i, j,
            )),
            13 => Some(linked::odo_core_manifest_alike(a, b, c, d, e, f, g, h)),
            14 => Some(linked::odo_core_manifest_apart(a, b)),
            15 => Some(linked::odo_core_manifest_tally(a, b, c)),
            16 => Some(linked::odo_core_manifest_processors(a)),
            17 => Some(linked::odo_core_manifest_piece(a, b, c, d, e, f, g, h, i)),
            18 => Some(linked::odo_core_manifest_enough(a, b, c, d)),
            19 => Some(linked::odo_core_manifest_disk(a, b, c)),
            20 => Some(linked::odo_core_manifest_extent(
                a, b, c, d, e, f, g, h, i, j, k, l,
            )),
            21 => Some(linked::odo_core_manifest_separate(
                a, b, c, d, e, f, g, h, i, j, k, l, m, n,
            )),
            22 => Some(linked::odo_core_manifest_stored(a, b, c)),
            _ => None,
        },
        accepted: [0x102, 4, 3, 2, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "memory map",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/memorymap.vectors")),
        fewest: 14645,
        call: |function, [a, b, c, d, e, ..]| match function {
            0 => Some(linked::odo_core_map_append(a, b, c)),
            1 => Some(linked::odo_core_map_access(a, b, c, d, e)),
            2 => Some(linked::odo_core_map_buffer(a, b, c, d, e)),
            _ => None,
        },
        accepted: [0x4104, 0x4000, 0x1000, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "exception",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/exception.vectors")),
        fewest: 7074,
        call: |function, [a, b, c, ..]| match function {
            0 => Some(linked::odo_core_exception_vector(a, b)),
            1 => Some(linked::odo_core_exception_syndrome(a, b, c)),
            2 => Some(linked::odo_core_exception_status(a, b)),
            _ => None,
        },
        accepted: [1, 0x9000_0046, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "system register",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/systemregister.vectors")),
        fewest: 7606,
        call: |function, [a, b, ..]| match function {
            0 => Some(linked::odo_core_sysreg_view(a, b)),
            1 => Some(linked::odo_core_sysreg_classify(a)),
            _ => None,
        },
        // No rule covers it, so every comparison is made.
        accepted: [0x6230_e419, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "power",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/power.vectors")),
        fewest: 18352,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(linked::odo_core_power_argument(a, b)),
            1 => Some(linked::odo_core_power_outcome(a, b, c, d, e, f)),
            2 => Some(linked::odo_core_power_next(a, b, c, d, e)),
            3 => Some(linked::odo_core_power_resumed(a, b, c, d)),
            4 => Some(linked::odo_core_power_starts(a)),
            _ => None,
        },
        // `PSCI_FEATURES` of a call that is not there.
        accepted: [0x8400_000a, 0x8400_0007, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "kernel image",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/kernelimage.vectors")),
        fewest: 12814,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(linked::odo_core_image_initramfs(a, b, c, d, e, f)),
            1 => Some(linked::odo_core_image_kernel(a, b, c, d, e, f)),
            2 => Some(linked::odo_core_image_tree(a, b, c, d, e, f)),
            _ => None,
        },
        accepted: [
            0x4010_0000,
            0x1000_0000,
            0x8_0000,
            0x200_0000,
            0x644d_5241,
            0x1ff_0000,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: BUDGET,
    },
    Core {
        name: "device tree",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/devicetree.vectors")),
        fewest: 162_762,
        call: |function, [a, b, c, d, e, f, g, h, i, ..]| match function {
            0 => Some(linked::odo_core_device_tree_length(a, b, c, d, e)),
            1 => Some(linked::odo_core_device_tree_word(a, b, c, d, e, f, g, h, i)),
            2 => Some(linked::odo_core_device_tree_fits(a, b, c, d, e, f)),
            _ => None,
        },
        // A word of the strings, which the most comparisons come before.
        accepted: [
            860,
            8,
            61,
            0x1000_0000,
            0x4200_0000,
            0x4212_3456,
            0b11_0111,
            0,
            0x200_0000,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: TREE_BUDGET,
    },
    Core {
        name: "distributor",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/distributor.vectors")),
        fewest: 94892,
        call: |function, [a, b, c, d, e, f, g, h, i, j, ..]| match function {
            0 => Some(linked::odo_core_distributor_register(a, b)),
            1 => Some(linked::odo_core_distributor_write(a, b, c, d)),
            2 => Some(linked::odo_core_distributor_read(a, b, c, d)),
            3 => Some(linked::odo_core_distributor_pending(a, b, c, d, e, f)),
            4 => Some(linked::odo_core_distributor_recipients(a, b, c)),
            5 => Some(linked::odo_core_distributor_put(a, b, c)),
            6 => Some(linked::odo_core_distributor_risen(a, b, c, d, e)),
            7 => Some(linked::odo_core_distributor_type(a, b)),
            8 => Some(linked::odo_core_distributor_forwarded(
                a, b, c, d, e, f, g, h, i, j,
            )),
            9 => Some(linked::odo_core_distributor_urgent(a, b, c, d, e)),
            10 => Some(linked::odo_core_distributor_sender(a, b, c)),
            11 => Some(linked::odo_core_distributor_stale(a, b, c, d, e, f)),
            12 => Some(linked::odo_core_distributor_received(a, b)),
            _ => None,
        },
        // Clears senders of an interrupt, which every other kind comes before.
        accepted: [
            0x0404_0900_000b,
            0xffff_ffff_ffff,
            0x0102_0304,
            8,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: BUDGET,
    },
    Core {
        name: "timer",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/timer.vectors")),
        fewest: 11092,
        call: |function, [a, b, c, d, ..]| match function {
            0 => Some(linked::odo_core_timer_count(a, b)),
            1 => Some(linked::odo_core_timer_read(a, b, c, d)),
            2 => Some(linked::odo_core_timer_control(a)),
            3 => Some(linked::odo_core_timer_remaining(a, b)),
            4 => Some(linked::odo_core_timer_line(a, b, c)),
            5 => Some(linked::odo_core_timer_armed(a)),
            6 => Some(linked::odo_core_timer_delay(a, b)),
            _ => None,
        },
        // Reads the control register of a timer whose line is up.
        accepted: [2, 1, 100, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "virtio transport",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/virtiotransport.vectors")),
        fewest: 98112,
        call: |function, [a, b, c, d, e, f, g, h, i, ..]| match function {
            0 => Some(linked::odo_core_transport_place(a, b)),
            1 => Some(linked::odo_core_transport_read(a, b, c, d, e, f, g, h, i)),
            2 => Some(linked::odo_core_transport_write(a, b, c, d, e, f)),
            3 => Some(linked::odo_core_transport_status(a, b, c, d, e)),
            4 => Some(linked::odo_core_transport_area(a, b, c, d)),
            5 => Some(linked::odo_core_transport_enable(a, b, c, d)),
            6 => Some(linked::odo_core_transport_hears(a, b)),
            7 => Some(linked::odo_core_transport_signal(a, b)),
            8 => Some(linked::odo_core_transport_renew(a)),
            9 => Some(linked::odo_core_transport_reset(a)),
            10 => Some(linked::odo_core_transport_line(a)),
            11 => Some(linked::odo_core_transport_stops(a, b, c)),
            12 => Some(linked::odo_core_transport_stopped(a, b)),
            _ => None,
        },
        // Reads a register that is not there, which every other one comes before.
        accepted: [0x100, 4, 15, 0, 0, 2, 0, 256, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "virtio device",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/virtiodevice.vectors")),
        fewest: 18062,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => {
                let [buffer_limit, buffer_count, block_size] =
                    [d, e, f].map(|word| u32::try_from(word).unwrap_or(0));
                let limits = BlockLimits {
                    capacity: c,
                    buffer_limit,
                    buffer_count,
                    block_size,
                };
                Some(Configuration::block(limits).read(a, width(b.trailing_zeros().into())))
            }
            1 => Some(match block(a, [b, c].map(Untrusted::new), d, e) {
                Block::Refuse => 0,
                Block::Read(sector) if sector == c => 1,
                Block::Write(sector) if sector == c => 2,
                Block::Flush => 3,
                Block::Name => 4,
                Block::Failed => 5,
                Block::Unsupported => 6,
                Block::Read(_) | Block::Write(_) => return None,
            }),
            2 => Some(match sent(Untrusted::new(a), b, c) {
                Sent::Refuse => 0,
                Sent::Drop => 1,
                Sent::Frame(length) => length,
            }),
            3 => Some(frame_fits(a, b).into()),
            4 => {
                let [a0, a1, a2, a3, a4, a5, ..] = c.to_le_bytes();
                let address = LinkAddress::new([a0, a1, a2, a3, a4, a5]);
                let packet = u16::try_from(d).ok()?;
                let configuration = Configuration::network(address, packet);
                Some(configuration.read(a, width(b.trailing_zeros().into())))
            }
            5 => {
                let [columns, rows] = [u16::try_from(c).ok()?, u16::try_from(d).ok()?];
                let configuration = Configuration::console(columns, rows);
                Some(configuration.read(a, width(b.trailing_zeros().into())))
            }
            6 => Some(Configuration::socket(c).read(a, width(b.trailing_zeros().into()))),
            _ => None,
        },
        // Reads 8 sectors.
        accepted: [2048, 0, 2040, 16, 4097, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "virtqueue",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/virtqueue.vectors")),
        fewest: 32486,
        call: |function, [a, b, c, d, ..]| match function {
            0 => Some(linked::odo_core_virtqueue_waiting(a, b, c)),
            1 => Some(linked::odo_core_virtqueue_check(a, b)),
            2 => Some(linked::odo_core_virtqueue_admit(a, b, c)),
            3 => Some(linked::odo_core_virtqueue_mark(a, b)),
            4 => Some(linked::odo_core_virtqueue_next(a)),
            5 => Some(linked::odo_core_virtqueue_slot(a, b)),
            6 => Some(linked::odo_core_virtqueue_advance(a)),
            7 => Some(linked::odo_core_virtqueue_element(a, b)),
            8 => Some(linked::odo_core_virtqueue_owe(a)),
            9 => Some(linked::odo_core_virtqueue_signal(a, b, c, d)),
            _ => None,
        },
        // A buffer to write, after another.
        accepted: [
            0x7_0003_0000_1000,
            0x2_0000_1000,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: BUDGET,
    },
    Core {
        name: "windows",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/windows.vectors")),
        fewest: 18583,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(linked::odo_core_windows_screen(a, b)),
            1 => Some(linked::odo_core_windows_place(a, b, c, d, e, f)),
            2 => Some(linked::odo_core_windows_start(a, b)),
            3 => Some(linked::odo_core_windows_look(a, b, c, d)),
            _ => None,
        },
        // Places a window that fits.
        accepted: [1280, 720, 100, 100, 640, 480, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "display",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/display.vectors")),
        fewest: 8624,
        call: |function, [a, b, c, d, e, f, g, ..]| match function {
            0 => Some(linked::odo_core_display_fenced(a, b)),
            1 => Some(linked::odo_core_display_command(a, b, c, d, e, f, g)),
            2 => Some(linked::odo_core_display_fits(a, b)),
            3 => Some(linked::odo_core_display_has(a, b, c)),
            4 => Some(linked::odo_core_display_target(a, b)),
            5 => Some(linked::odo_core_display_last(a, b, c, d)),
            6 => Some(linked::odo_core_display_stretch(a, b)),
            7 => Some(linked::odo_core_display_run(a, b, c)),
            _ => None,
        },
        // Copies a part of a picture.
        accepted: [
            0,
            56,
            0x1_0000_0105,
            0,
            0x1_0000_0001,
            0,
            1,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        budget: BUDGET,
    },
    Core {
        name: "focus",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/focus.vectors")),
        fewest: 3924,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(linked::odo_core_focus_mark(a, b, c)),
            1 => Some(linked::odo_core_focus_key(a, b, c, d, e, f)),
            2 => Some(linked::odo_core_focus_differs(a, b)),
            _ => None,
        },
        // Tells the listener that a key went down.
        accepted: [30, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "multiplexer",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/multiplexer.vectors")),
        fewest: 13924,
        call: |function, [a, b, c, ..]| match function {
            0 => Some(linked::odo_core_multiplexer_clean(a, b)),
            1 => Some(linked::odo_core_multiplexer_place(a, b)),
            2 => Some(linked::odo_core_multiplexer_hear(a, b, c)),
            _ => None,
        },
        // Shows a letter.
        accepted: [0, 0x61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "input devices",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/virtioinput.vectors")),
        fewest: 7928,
        call: |function, [a, b, c, d, ..]| match function {
            0 => Some(linked::odo_core_input_configuration(a, b, c)),
            1 => Some(linked::odo_core_input_event(a, b, c, d)),
            2 => Some(linked::odo_core_input_question(a, b, c, d)),
            _ => None,
        },
        // Writes that a key went down.
        accepted: [0, 1, 30, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "switch",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/switch.vectors")),
        fewest: 22126,
        call: |function, [a, b, c, d, e, f, g, ..]| match function {
            1 => Some(linked::odo_core_switch_delivers(a, b, c, d, e, f, g)),
            _ => None,
        },
        // Delivers a frame to its one receiver.
        accepted: [2, 0, 1, 2, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "clock",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/clock.vectors")),
        fewest: 9657,
        call: |function, [a, b, c, d, ..]| match function {
            0 => Some(linked::odo_core_clock_write(a, b, c, d)),
            1 => Some(linked::odo_core_clock_read(a, b, c)),
            _ => None,
        },
        // Reads the time.
        accepted: [0, 1_800_000_000, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "extent",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/extent.vectors")),
        fewest: 33_816,
        call: |function, [a, b, c, d, e, f, g, ..]| match function {
            1 => Some(linked::odo_core_extent_place(a, b, c, d, e, f, g)),
            2 => Some(linked::odo_core_extent_marked(a, b)),
            3 => Some(linked::odo_core_extent_mark(a, b)),
            _ => None,
        },
        // A sector that was changed.
        accepted: [99, 5000, 100, 2, 9000, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "socket",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/socket.vectors")),
        fewest: 12_138,
        call: |function, [a, b, c, d, e, f, g, h, i, j, ..]| match function {
            1 => Some(linked::odo_core_socket_judge(a, b, c, d, e, f, g)),
            2 => Some(linked::odo_core_socket_word(a, b, c, d, e, f, g, h, i, j)),
            3 => Some(linked::odo_core_socket_piece(a, b)),
            _ => None,
        },
        accepted: [1, 1, 4, 3, 0x5_0001_0000_0064, 144, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "allowance",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/allowance.vectors")),
        fewest: 24567,
        call: |function, [a, b, c, d, e, ..]| match function {
            0 => Some(linked::odo_core_allowance_after(a, b, c, d)),
            1 => Some(linked::odo_core_allowance_grant(a, b, c, d, e)),
            2 => Some(linked::odo_core_allowance_delay(a, b, c, d)),
            _ => None,
        },
        // Gives some of what is wanted.
        accepted: [5000, 5100, 64, 100, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "watchdog",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/watchdog.vectors")),
        fewest: 86784,
        call: |function, [a, b, c, d, e, f, ..]| match function {
            0 => Some(linked::odo_core_watchdog_pass_last(a, b, c, d)),
            1 => Some(linked::odo_core_watchdog_pass_status(a, b, c, d)),
            2 => Some(linked::odo_core_watchdog_write_status(a, b, c)),
            3 => Some(linked::odo_core_watchdog_write_ticks(a, b, c)),
            4 => Some(linked::odo_core_watchdog_write_last(a, b, c, d, e, f)),
            5 => Some(linked::odo_core_watchdog_read(a, b, c, d)),
            6 => Some(linked::odo_core_watchdog_quiet(a, b, c)),
            _ => None,
        },
        // One whose time is over twice.
        accepted: [1, 100, 1000, 1102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
    Core {
        name: "lifecycle",
        vectors: include_str!(concat!(env!("OUT_DIR"), "/lifecycle.vectors")),
        fewest: 6000,
        call: |function, [a, b, c, d, e, ..]| match function {
            0 => Some(linked::odo_core_lifecycle_asks(a, b, c)),
            1 => Some(linked::odo_core_lifecycle_next(a, b, c, d)),
            2 => Some(linked::odo_core_lifecycle_origin(a, b, c, d, e)),
            3 => Some(linked::odo_core_lifecycle_since(a, b, c)),
            4 => Some(linked::odo_core_lifecycle_starts(a, b)),
            _ => None,
        },
        // Starts a guest again that hung.
        accepted: [0, 8, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        budget: BUDGET,
    },
];

impl Core {
    /// Compares `call` with the specification on every vector and returns how
    /// many there were.
    pub(crate) fn replay(
        &self,
        call: impl Fn(u64, Inputs) -> Option<u64>,
    ) -> Result<usize, Failure> {
        let mut count = 0;
        for line in self.vectors.lines() {
            let malformed = Failure::Malformed(count);
            let mut numbers = line.split(' ').map(str::parse::<u64>);
            let mut next = || numbers.next()?.ok();
            let function = next().ok_or(malformed)?;
            let mut inputs = [0; 14];
            let mut expected = next().ok_or(malformed)?;
            for word in &mut inputs {
                let Some(after) = next() else { break };
                *word = expected;
                expected = after;
            }
            if next().is_some() {
                return Err(malformed);
            }
            if call(function, inputs).ok_or(malformed)? != expected {
                return Err(Failure::DiffersAt(count));
            }
            count += 1;
        }
        if count < self.fewest {
            return Err(Failure::Malformed(count));
        }
        Ok(count)
    }
}
