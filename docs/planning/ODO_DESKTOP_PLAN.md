# The desktop: one screen, one keyboard, several VMs

The design behind decisions D28 and D29.  The rows are in the
[workstream plan](ODO_VMM_WORKSTREAM_PLAN.md): VM16.17 to VM16.25 and VM17.8 to VM17.10.
The formats of the devices are specified (VM16.17), the manifest says who has a window (VM16.18), and
proved cores say who draws each pixel (VM16.19), what a guest's screen device does (VM16.20) and who hears the keyboard
(VM16.21).  Of the services, these parts are written and run on the test bench (D31): what serves a guest's screen, keyboard and pointer
(`odo-screen`, `odo-input` and the monitor's registers for them), what draws the windows and the bar (`odo-compositor`), and what
chooses the window that hears (`odo-seat`).  Two Linux guests run there side by side, each in a window.  Nothing else here is built.

## 1. What the user gets

Several VMs show their windows on one screen.  Odo draws each window's frame, in the color and with the
name that the manifest gives its VM.  A bar that is always visible names the VM that hears the keyboard.
Keys and mouse movements go to that VM and to no other.  One key chord belongs to Odo: no VM
hears it, and it always leads back to Odo's own choice of window.

A guest uses the drivers that Linux has: `virtio-gpu` without 3D, and `virtio-input`.  It sees one screen, a
keyboard without lights, and a pointer that says where it is.

## 2. The parts

| Part | Holds | Trusted for |
|---|---|---|
| Display driver | the memory of one frame, after asking the firmware for it once | showing what the screen service gives it |
| Display device's backend, one for each VM | that VM's pictures, copied from its pool or window into slots | nothing beyond its own VM: it is in the VM's domain |
| Screen service | a share of every VM's slots, to read; the window list | keeping VMs' pictures apart, and drawing frames and bar truthfully.  It sees every window |
| Input service | the seat's events; the focus | giving each event to one VM.  It sees every key |
| USB driver | the USB controllers' registers and its own buffers | see §4 |

The screen service and the input service are separate programs.  The first sees no keys, and the second
sees no pictures; the input service tells the screen service only where the pointer and the focus
are.  Neither can read a VM's memory: the screen service reads slots, which Odo's programs hold, and
only the backends of the VM's own domain reach its pool or window (D10, D27).

**Nothing comes back from the screen or goes back to the seat.**  Two VMs that are isolated from each other
have labels with no flow either way.  The screen service hears from both, so its label is above both and the kernel
lets it answer neither.  The input service tells both, so its label is below both and neither can answer it.  So
the copy is made on the VM's side, which can answer the guest itself, and the screen service only reads.  If a guest
draws while its picture is read, its own window may show half of each picture.  In the same way
events that a VM does not collect in time are lost, but a lost event leaves no key held: `odo-input`
remembers what the VM was told, and `settle` (VM16.21) says what to tell it next.

**What is proved** (the cores of VM16.19 to VM16.21):

* each pixel of the screen has one owner, and no guest's picture reaches a frame, the bar or another window;
* copying a guest's picture stays inside the memory that it attached and inside that VM's slots, in bounded work;
* an event reaches the VM in focus alone, and the chord reaches none;
* a VM that loses the focus sees every key it held go up, so a held key cannot leak into the next VM.

**What is not.**  A guest may draw a false frame inside its own window; the bar is what to believe.
What a user types into the wrong window is lost to that window.  The Raspberry Pi's
firmware draws the frame on the wire and is trusted, as it is for booting.

**Side channels.**  A drawing command is answered when the picture is in the VM's own slot, not when it is on
the screen, so its answer does not depend on which windows cover it.  Time on a shared core
stays a channel (D14).

## 3. The manifest

*In the manifest since v0.2.16 (VM16.18).*  It has one screen and one seat, or neither: the row names the screen
service and the input service.  A VM may have a window, with a name, a color, a largest size, its number of picture
slots and the region they are in, and may ask to hear input.  The validator refuses

* two windows that show the same name in the same color.  A name has only letters, digits and hyphens, so nothing
  in it is invisible;
* slots in a region that is not held on the VM's own side, that has no room for them, or that another window names;
* a window whose VM has no declared flow to the screen service, and hearing where the input service has none to the VM;
* one program as both services.

A picture of 1920 by 1080 takes 7.9 MiB, so slots are the largest memory cost of a window,
and each VM's domain pays for its own.

**The pool has to hold every picture that the guest has, whole and all the time.**  Measured on 2026-12-27: Ubuntu's kernel of
`guests/linux.json` with its own `virtio-gpu` module, on QEMU 8.2.2's `virt` machine and its screen device, with a
`restricted-dma-pool` for that device alone.

| Screen | Pool | What happened |
|---|---|---|
| 1280 by 720 | 8 MiB | every pixel arrives.  The one picture keeps 3.5 MiB of the pool for as long as it exists |
| 1920 by 1080 | 8 MiB | no screen: the picture needs 7.9 MiB in one attachment, and the driver finds no room beside its queues |
| 1920 by 1080 | 16 MiB | every pixel arrives |

* The pool is taken in pieces of at most 256 KiB: 42 pieces for 1280 by 720 and 66 for 1920 by 1080, some of only
  one page.  So a device that allows as many pieces as a picture has pages refuses no picture of Linux's.
* Before each copy that the driver asks for, Linux copies the *whole* picture into the pool, even if one line changed
  (`dma_sync_sgtable_for_device` in `virtgpu_vq.c` of Linux 6.8).  Odo copies only the part that the driver then names.
  On the test bench Ubuntu's 6.8.0-151 named the whole picture too, although the program had said which part it drew
  (`DIRTYFB`), so a small change cost a copy of all of it.  VM16.23 must measure this before it sets a budget for drawing.
* A window of ordinary memory (D27) uses the same bounce buffer, so the same holds for it, and the validator refuses
  the two together (v0.3.3).  That is read from the
  code, not measured.

So a machine with a window has a pool for it beside the disk's, with room for as many pictures as it has slots.  It is the
region of the machine's RAM that begins there, and the validator refuses one that is smaller than the pictures
that are kept.  The test bench gives 16 MiB for 1024 by 768.

## 4. Who drives USB and Ethernet

*Decided by the owner on 2026-12-26 (D29): native drivers for both, the first line of the table.*

RP1, the board's I/O chip, holds two USB controllers and the Ethernet controller behind **one** PCIe
function.  They reach memory through the same inbound window of the same root complex, so D12's window
cannot keep one of them from the memory of another.  A guest that is given the Ethernet controller could
use it to read the buffers the keyboard's reports land in.

| Choice | Effect on typing | Cost |
|---|---|---|
| **Native drivers for both** (chosen) | No guest holds a device on RP1.  Each driver's addresses come from a proved core.  A driver whose Rust code is taken over could still misuse its device | a USB driver and an Ethernet driver |
| One Linux driver VM for both | Whoever takes over that VM reads the typing and can fake it | the least code; possible only if VM4.9 confirms the window |
| Native USB driver, network on a card | The card sits behind the external connector's own root complex, with its own window, and can go to a driver VM if VM4.9 confirms that window too | a USB driver, a card, and the built-in Ethernet stays unused |

The two drivers, and the SD card's, come from a first-party repository of their own, odo-drive (D30).  The
validator refuses a manifest that gives a guest any device behind the PCIe
function that carries the seat's keyboard (VM17.1).

**A USB device is an adversary.**  It may lie in every descriptor and report, and it may claim to be a
keyboard.  Parsing is a core's work.  A keyboard that is plugged in while the machine runs is
used only after the user accepts it with a device that is already accepted; the first one at start is taken
as it is.

**Memory.**  The device tree files for the Raspberry Pi 5, in Linux and in Raspberry Pi's own kernel
(read on 2026-12-26), do not say `dma-coherent` on any node.  So these devices are taken not to snoop the
processor's caches.  A driver then needs uncached memory, or must clean and invalidate the cache around each
transfer.  seLe4n allows the second since its v0.38.12, and not the first (need X18).  This holds for the SD card driver (VM16.5) as well.
Cleaning and invalidating would be enough for USB and the SD card; Ethernet's descriptor rings need uncached memory.

## 5. The display

The firmware allocates a frame when asked through its mailbox and shows whatever the frame's memory holds.  That
needs no driver for the display hardware.  According to the bare-metal library Circle, a program on this
board cannot choose the resolution, so Odo takes the one the firmware gives.

The graphics processor is given to nobody.  Its IOMMU, as the proposed Linux driver describes it, translates one
4 GiB range at a high address and passes every other address through to memory, and it does not
tell the devices behind it apart.  So it does not confine a guest.  Guests therefore draw in software.

## 6. Order

The specifications and cores (VM16.17 to VM16.21) need no kernel and can be written now.  The services wait for
the runtime on seLe4n and for guests.  Until the USB driver is part of Odo (VM17.8), input comes from a script in
development builds, as it does on the test bench now.  rpi5_machine emulates RP1's USB controllers (X4), and
odo-drive's USB driver runs on them (X20).  rpi5_machine emulates the firmware's
framebuffer too (X19), up to 1024 by 768 at 32 bits.
