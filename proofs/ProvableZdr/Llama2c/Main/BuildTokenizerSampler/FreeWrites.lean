import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeLinked
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Free

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
open X86Proofs.VM LinuxUser Img

open Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- The binary's complete free closure has checked guards for every physical write. -/
theorem freeWrites : ClosureWrites FreeReach.certificate := by
  intro f e member lookup
  by_cases common : f ∈ sharedSymbols
  · exact sharedWrites common lookup
  have known : f ∈ (["free", "__libc_free", "get_meta", "nontrivial_free"] : List Sym) := by
    change 0 < FreeReach.blockCount f at member
    unfold FreeReach.blockCount at member
    split at member <;> simp_all [sharedSymbols]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl
  · registered_write lookup "free" Fn.free.fn place_free free
  · registered_write lookup "__libc_free" Fn.__libc_free.fn place___libc_free libcFree
  · registered_write lookup "get_meta" Fn.get_meta.fn place_get_meta getMeta
  · registered_write lookup "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free nontrivialFree

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
