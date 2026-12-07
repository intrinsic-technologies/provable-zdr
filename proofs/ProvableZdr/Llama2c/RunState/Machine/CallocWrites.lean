import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocatorWrites
import ProvableZdr.Llama2c.RunState.Machine.CallocReach
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs.VM LinuxUser Img Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteForms
open Mallocng.ScratchDepth.Interior
open Llama2c.Main.BuildTokenizerSampler.WriteCheck

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

certify_file_blocks calloc 23 as callocBlocks
certify_file_blocks __malloc_allzerop 34 as zeroBlocks
certify_file_blocks memset 14 as memsetBlocks

/-- The zero-test and memset are the two additional native callees reached by
    calloc after malloc returns. The errno helper shares an existing proof. -/
theorem callocWrapperWrites {f : Sym} (wrapper : f∈["calloc","__malloc_allzerop","memset","__errno_location"]) :
    SymbolWrites f := by
  intro e found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at wrapper
  rcases wrapper with rfl|rfl|rfl|rfl
  · registered_write found "calloc" Fn.calloc.fn place_calloc callocBlocks
  · registered_write found "__malloc_allzerop" Fn.__malloc_allzerop.fn place___malloc_allzerop zeroBlocks
  · registered_write found "memset" Fn.memset.fn place_memset memsetBlocks
  · exact sharedWrites (by decide : "__errno_location"∈sharedSymbols) found

/-- The published malloc certificate covers the shared native symbols. -/
theorem callocWrites : ClosureWrites CallocReach.certificate := by
  intro f e member found
  rcases CallocReach.members member with heap|extra
  · exact mallocWrites heap found
  · apply callocWrapperWrites _ found
    exact List.mem_append_left ["__errno_location"] extra

end ProvableZdr.Llama2c.RunState.Machine
