import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Symbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.LockOperands
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLibcMallocImpl
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMallocAllocMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMallocAllzerop
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMprotect
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeAllocSlot
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeCalloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMalloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMemcpy
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMemset

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86Proofs.VM ProvableZdr.Llama2c.Img
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem symbolLibcMallocImpl : Symbol "__libc_malloc_impl" := by
  check_symbol "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl Fn.__libc_malloc_impl.instrs_from0 Fn.__libc_malloc_impl.blocks_past Fn.__libc_malloc_impl.instrs_b0
    72 decodeLibcMallocImpl, (quickBlocks (n := 72) (blocks := Fn.__libc_malloc_impl.instrs_from0)
      (first := Fn.__libc_malloc_impl.instrs_b0 place___libc_malloc_impl) (by decide +kernel))

theorem symbolMallocAllocMeta : Symbol "__malloc_alloc_meta" := by
  check_symbol "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta Fn.__malloc_alloc_meta.instrs_from0 Fn.__malloc_alloc_meta.blocks_past Fn.__malloc_alloc_meta.instrs_b0
    47 decodeMallocAllocMeta, (quickBlocks (n := 47) (blocks := Fn.__malloc_alloc_meta.instrs_from0)
      (first := Fn.__malloc_alloc_meta.instrs_b0 place___malloc_alloc_meta) (by decide +kernel))

theorem symbolMallocAllzerop : Symbol "__malloc_allzerop" := by
  check_symbol "__malloc_allzerop" Fn.__malloc_allzerop.fn place___malloc_allzerop Fn.__malloc_allzerop.instrs_from0 Fn.__malloc_allzerop.blocks_past Fn.__malloc_allzerop.instrs_b0
    34 decodeMallocAllzerop, (quickBlocks (n := 34) (blocks := Fn.__malloc_allzerop.instrs_from0)
      (first := Fn.__malloc_allzerop.instrs_b0 place___malloc_allzerop) (by decide +kernel))

theorem symbolMmap : Symbol "__mmap" := by
  check_symbol "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.instrs_from0 Fn.__mmap.blocks_past Fn.__mmap.instrs_b0
    16 decodeMmap, (quickBlocks (n := 16) (blocks := Fn.__mmap.instrs_from0)
      (first := Fn.__mmap.instrs_b0 place___mmap) (by decide +kernel))

theorem symbolMprotect : Symbol "__mprotect" := by
  check_symbol "__mprotect" Fn.__mprotect.fn place___mprotect Fn.__mprotect.instrs_from0 Fn.__mprotect.blocks_past Fn.__mprotect.instrs_b0
    4 decodeMprotect, (quickBlocks (n := 4) (blocks := Fn.__mprotect.instrs_from0)
      (first := Fn.__mprotect.instrs_b0 place___mprotect) (by decide +kernel))

private theorem allocSlotBlocks (b : Nat) (inside : b < 137) :
    GuardedBlock (List.getD Fn.alloc_slot.instrs_from0 b (Fn.alloc_slot.instrs_b0 place_alloc_slot)) := by
  have checked : ∀ j : Fin 137, (([12] : List Nat).contains j.val || quick (List.getD Fn.alloc_slot.instrs_from0 j.val (Fn.alloc_slot.instrs_b0 place_alloc_slot))) = true := by decide +kernel
  by_cases h12 : b = 12
  · subst b; exact allocSlot12
  apply quick_sound
  have row := checked ⟨b,inside⟩
  simpa [List.contains_cons,h12] using row

theorem symbolAllocSlot : Symbol "alloc_slot" := by
  check_symbol "alloc_slot" Fn.alloc_slot.fn place_alloc_slot Fn.alloc_slot.instrs_from0 Fn.alloc_slot.blocks_past Fn.alloc_slot.instrs_b0
    137 decodeAllocSlot, allocSlotBlocks

theorem symbolCalloc : Symbol "calloc" := by
  check_symbol "calloc" Fn.calloc.fn place_calloc Fn.calloc.instrs_from0 Fn.calloc.blocks_past Fn.calloc.instrs_b0
    23 decodeCalloc, (quickBlocks (n := 23) (blocks := Fn.calloc.instrs_from0)
      (first := Fn.calloc.instrs_b0 place_calloc) (by decide +kernel))

theorem symbolMalloc : Symbol "malloc" := by
  check_symbol "malloc" Fn.malloc.fn place_malloc Fn.malloc.instrs_from0 Fn.malloc.blocks_past Fn.malloc.instrs_b0
    1 decodeMalloc, (quickBlocks (n := 1) (blocks := Fn.malloc.instrs_from0)
      (first := Fn.malloc.instrs_b0 place_malloc) (by decide +kernel))

theorem symbolMemcpy : Symbol "memcpy" := by
  check_symbol "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.instrs_from0 Fn.memcpy.blocks_past Fn.memcpy.instrs_b0
    8 decodeMemcpy, (quickBlocks (n := 8) (blocks := Fn.memcpy.instrs_from0)
      (first := Fn.memcpy.instrs_b0 place_memcpy) (by decide +kernel))

theorem symbolMemset : Symbol "memset" := by
  check_symbol "memset" Fn.memset.fn place_memset Fn.memset.instrs_from0 Fn.memset.blocks_past Fn.memset.instrs_b0
    14 decodeMemset, (quickBlocks (n := 14) (blocks := Fn.memset.instrs_from0)
      (first := Fn.memset.instrs_b0 place_memset) (by decide +kernel))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
