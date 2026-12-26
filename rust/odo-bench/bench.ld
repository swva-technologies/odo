/* SPDX-License-Identifier: MIT */
/* The stand-in for the kernel, in the RAM of QEMU's `virt` machine, above the device tree
   QEMU places at its base.  `src/bare_metal.rs` says what the rest of the RAM is for. */
ENTRY(_start)
SECTIONS
{
  . = 0x40100000;
  .text : { KEEP(*(.text.start)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x40000; __stack_top = .; }
  ASSERT(. < 0x47fff000, "the program reaches the guest's files")
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
