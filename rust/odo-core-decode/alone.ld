/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Links the core by itself.  An undefined symbol fails this link: the core
   refers to nothing outside itself, Lean's allocator included.  So does
   writable data: Lean sets a compiled constant from its module's initialiser,
   which never runs here, so a core that read one would read 0. */
SECTIONS
{
  .text : { *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.* .bss .bss.* COMMON) }
  ASSERT(SIZEOF(.data) == 0, "the core reads a constant that only Lean's module initialiser would set; make it @[inline]")
}
