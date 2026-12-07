ENTRY(_start)
SECTIONS {
  .text 0x400000 : { *(.text .text.*) }
  .rodata ALIGN(4096) (READONLY) : { *(.rodata .rodata.* .data.rel.ro .data.rel.ro.* .got .got.*) }
  .data ALIGN(4096) : { *(.data .data.*) }
  .bss ALIGN(4096) (NOLOAD) : { gate_bss_start = .; *(.bss .bss.*) gate_bss_end = .; }
  INCLUDE images.ld
  hkdf_bss_start = ADDR(.Hkdf_bss);
  hkdf_bss_end = hkdf_bss_start + SIZEOF(.Hkdf_bss);
  aes_bss_start = ADDR(.AesGcm_bss);
  aes_bss_end = aes_bss_start + SIZEOF(.AesGcm_bss);
  gate_p256_scratch_end = p256_heap_start + 64K;
  ASSERT(gate_p256_scratch_end == p256_bss_start + SIZEOF(.P256_bss), "P256 scratch size")
  /DISCARD/ : { *(.eh_frame* .comment .note* .debug*) }
}
