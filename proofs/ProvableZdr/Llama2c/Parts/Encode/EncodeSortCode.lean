import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Qsort
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.QsortR
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Sift
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Trinkle
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Cycle
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.WrapperCmp
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Compare
import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Memcpy

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open NativeEncode Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Observe

private theorem linkedRows {fn e} (member : fn ∈ sortNames)
    (found : Img.image.entry fn = some e) : Rows e := by
  simp only [sortNames, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases Option.some.inj ((show Img.image.entry "qsort" = some ⟨Img.Fn.qsort.fn, Img.place_qsort⟩ from rfl).symm.trans found)
    exact Qsort.rows
  · cases Option.some.inj ((show Img.image.entry "__qsort_r" = some ⟨Img.Fn.__qsort_r.fn, Img.place___qsort_r⟩ from rfl).symm.trans found)
    exact QsortR.rows
  · cases Option.some.inj ((show Img.image.entry "sift" = some ⟨Img.Fn.sift.fn, Img.place_sift⟩ from rfl).symm.trans found)
    exact Sift.rows
  · cases Option.some.inj ((show Img.image.entry "trinkle" = some ⟨Img.Fn.trinkle.fn, Img.place_trinkle⟩ from rfl).symm.trans found)
    exact Trinkle.rows
  · cases Option.some.inj ((show Img.image.entry "cycle" = some ⟨Img.Fn.cycle.fn, Img.place_cycle⟩ from rfl).symm.trans found)
    exact Cycle.rows
  · cases Option.some.inj ((show Img.image.entry "wrapper_cmp" = some ⟨Img.Fn.wrapper_cmp.fn, Img.place_wrapper_cmp⟩ from rfl).symm.trans found)
    exact WrapperCmp.rows
  · cases Option.some.inj ((show Img.image.entry "compare" = some ⟨Img.Fn.compare.fn, Img.place_compare⟩ from rfl).symm.trans found)
    exact Compare.rows
  · cases Option.some.inj ((show Img.image.entry "memcpy" = some ⟨Img.Fn.memcpy.fn, Img.place_memcpy⟩ from rfl).symm.trans found)
    exact Memcpy.rows

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open NativeEncode Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Observe

/-- Certify the sort implementation, including wrapper_cmp and memcpy. -/
theorem encodeSortCode : Code sortNames := by
  constructor
  · intro fn e b body member found reach block
    have coverage : sortNames.all (fun f => decide (f ∈ Certificates.ChatCode.Closure.chatNoExitNames)) = true := by
      decide +kernel
    have reg := Certificates.ChatCode.RegisteredExt.chatRegisteredFull_all_noExit fn
      (of_decide_eq_true (List.all_eq_true.mp coverage _ member))
    exact ⟨(EncodeSortCode.linkedRows member found).writes b body block,reg.locality e found b reach body block⟩
  · intro l x t member _ ag run
    obtain ⟨e,found,_⟩ := (running_relation ag run).boundary.rip
    exact (EncodeSortCode.linkedRows member found).observe found ag run

end ProvableZdr.Llama2c.Parts.Encode
