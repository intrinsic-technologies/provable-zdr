import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Malloc
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Slot

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
open X86Proofs.VM LinuxUser Img

open Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- The binary's complete malloc closure has checked guards for every physical write. -/
theorem mallocWrites : ClosureWrites MallocReach.certificate := by
  intro f e member lookup
  by_cases common : f ∈ sharedSymbols
  · exact sharedWrites common lookup
  have known : f ∈ (["malloc", "__libc_malloc_impl", "__malloc_alloc_meta", "__mmap", "__mprotect", "alloc_slot", "memcpy"] : List Sym) := by
    change 0 < MallocReach.blockCount f at member
    unfold MallocReach.blockCount at member
    split at member <;> simp_all [sharedSymbols]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · registered_write lookup "malloc" Fn.malloc.fn place_malloc malloc
  · registered_write lookup "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl libcMalloc
  · registered_write lookup "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta allocMeta
  · registered_write lookup "__mmap" Fn.__mmap.fn place___mmap mmap
  · registered_write lookup "__mprotect" Fn.__mprotect.fn place___mprotect mprotect
  · registered_write lookup "alloc_slot" Fn.alloc_slot.fn place_alloc_slot allocSlot
  · registered_write lookup "memcpy" Fn.memcpy.fn place_memcpy memcpy

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
