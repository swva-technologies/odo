/* SPDX-License-Identifier: MIT */
/* The guest as an arm64 `Image`, linked for the start of the guest's RAM.  `run_test_bench.sh`
   takes the bytes that are to be in memory out of the linked file. */
ENTRY(_start)
SECTIONS
{
  . = 0x40000000;
  __image_start = .;
  .text : { KEEP(*(.text.start)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) . = ALIGN(8); }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x10000; __stack_top = .; }
  __image_size = ABSOLUTE(. - __image_start);
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
