import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry

/-! Compatibility re-exports of the generalized framework `DeadBlock` API
    (`ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry`). -/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

open ProvableZdr.Mallocng.ScratchDepth.Interior

abbrev DeadBlockExt := ProvableZdr.Mallocng.ScratchDepth.Interior.DeadBlock

abbrev deadBlockExt_of_list := @ProvableZdr.Mallocng.ScratchDepth.Interior.deadBlock_of_list

end ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt
