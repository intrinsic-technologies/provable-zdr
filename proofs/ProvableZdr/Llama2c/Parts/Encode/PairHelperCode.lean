import ProvableZdr.Llama2c.Parts.Encode.PairHelperCode.Wrappers

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace PairHelperCode

open X86Proofs.VM Img

private theorem __towriteCode : Code ["__towrite"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.__towrite.fn, place___towrite⟩)
  · decide
  · rfl
  · decide +kernel

private theorem __fwritexCode : Code ["__fwritex"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.__fwritex.fn, place___fwritex⟩)
  · decide
  · rfl
  · decide +kernel

private theorem pad_part_0Code : Code ["pad.part.0"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.pad_part_0.fn, place_pad_part_0⟩)
  · decide
  · rfl
  · decide +kernel

private theorem pop_argCode : Code ["pop_arg"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.pop_arg.fn, place_pop_arg⟩)
  · decide
  · rfl
  · decide +kernel

private theorem strnlenCode : Code ["strnlen"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.strnlen.fn, place_strnlen⟩)
  · decide
  · rfl
  · decide +kernel

private theorem memchrCode : Code ["memchr"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.memchr.fn, place_memchr⟩)
  · decide
  · rfl
  · decide +kernel

private theorem memsetCode : Code ["memset"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.memset.fn, place_memset⟩)
  · decide
  · rfl
  · decide +kernel

private theorem sn_writeCode : Code ["sn_write"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.sn_write.fn, place_sn_write⟩)
  · decide
  · rfl
  · decide +kernel

private theorem memcpyCode : Code ["memcpy"] := by
  apply PairCoreCode.regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region)
    (e := ⟨Fn.memcpy.fn, place_memcpy⟩)
  · decide
  · rfl
  · decide +kernel

/-- Each field of Code is local to the function containing the block or
running instruction, so singleton certificates can be combined by membership. -/
private theorem combine {names : List String} (certs : ∀ f ∈ names, Code [f]) : Code names := by
  constructor
  · intro fn e b body member
    exact (certs fn member).bodies (List.mem_singleton_self fn)
  · intro l x u member
    exact (certs u.fn member).observe (List.mem_singleton_self u.fn)

theorem helpers : Code formatNames := by
  apply combine
  intro f member
  simp only [formatNames, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sprintfCode
  · exact vsprintfCode
  · exact vsnprintfCode
  · exact vfprintfCode
  · exact __towriteCode
  · exact __fwritexCode
  · exact pad_part_0Code
  · exact pop_argCode
  · exact strnlenCode
  · exact memchrCode
  · exact memsetCode
  · exact sn_writeCode
  · exact memcpyCode

end PairHelperCode

/-- Certify the string-formatting wrappers, memory writer and byte helpers. -/
theorem pairHelperCode : Code formatNames := PairHelperCode.helpers

end ProvableZdr.Llama2c.Parts.Encode
