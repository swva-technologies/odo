/* SPDX-License-Identifier: MIT */
/* A guest as an arm64 `Image`, linked for the start of its RAM or for `__begins`.  `run_test_bench.sh`
   takes the bytes that are to be in memory out of the linked file. */
ENTRY(_start)
SECTIONS
{
  . = DEFINED(__begins) ? __begins : 0x40000000;
  __image_start = .;
  .text : { KEEP(*(.text.start)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) . = ALIGN(16); }
  __image_file_end = .;
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x10000; __stack_top = .; }
  __image_size = ABSOLUTE(. - __image_start);
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
