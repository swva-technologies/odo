/* SPDX-License-Identifier: MIT */
/* A Linux program at a fixed address.  What it may do with a page differs from part to part,
   so each part begins a page of the largest size that Linux has here. */
ENTRY(_start)
SECTIONS
{
  . = 0x400000 + SIZEOF_HEADERS;
  .text : { *(.text .text.*) }
  . = ALIGN(0x10000);
  .rodata : { *(.rodata .rodata.*) }
  . = ALIGN(0x10000);
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
