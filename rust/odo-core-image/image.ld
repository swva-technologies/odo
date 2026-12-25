/* SPDX-License-Identifier: GPL-3.0-or-later */
/* The test program in the RAM of QEMU's `virt` machine, above the device tree
   QEMU places at its base. */
ENTRY(_start)
SECTIONS
{
  . = 0x40100000;
  .text : { KEEP(*(.text.start)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x60000; __stack_top = .; }
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
