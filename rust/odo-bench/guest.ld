/* SPDX-License-Identifier: MIT */
/* The guest as an arm64 `Image`.  It is linked for the start of the guest's RAM and kept
   where the bench looks for a kernel's file, with a description in front.  QEMU puts
   each part at its load address. */
ENTRY(_start)
SECTIONS
{
  .files 0x47fff000 : AT(0x47fff000) { QUAD(__file_end - __image_start) QUAD(0) QUAD(0) }
  . = 0x40000000;
  __image_start = .;
  .text : AT(0x48000000) { KEEP(*(.text.start)) *(.text .text.*) }
  .rodata : AT(LOADADDR(.text) + ADDR(.rodata) - __image_start) { *(.rodata .rodata.*) }
  .data : AT(LOADADDR(.text) + ADDR(.data) - __image_start) { *(.data .data.*) . = ALIGN(8); }
  __file_end = .;
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x10000; __stack_top = .; }
  __image_size = ABSOLUTE(. - __image_start);
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
