/* SPDX-License-Identifier: GPL-3.0-or-later */
/* The image of a component.  Each kind of access is a segment of its own, on
   its own pages, and none is both writable and executable.  The stack is the
   lowest thing in the image and grows down, so overrunning it leaves the
   image and faults instead of reaching the component's own data. */
ENTRY(_start)
PHDRS
{
  stack PT_LOAD FLAGS(6);
  code PT_LOAD FLAGS(5);
  constants PT_LOAD FLAGS(4);
  data PT_LOAD FLAGS(6);
}
SECTIONS
{
  . = 0x200000;
  .stack (NOLOAD) : { KEEP(*(.bss.component_stack)) __stack_top = .; } :stack
  . = ALIGN(0x1000);
  .text : { KEEP(*(.text.start)) *(.text .text.*) } :code
  . = ALIGN(0x1000);
  .rodata : { *(.rodata .rodata.*) } :constants
  . = ALIGN(0x1000);
  .data : { *(.data .data.*) } :data
  .bss (NOLOAD) : { *(.bss .bss.* COMMON) } :data
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
  ASSERT(SIZEOF(.stack) >= 0x1000, "the component has no stack; declare its entry with odo_rt::entry!")
}
