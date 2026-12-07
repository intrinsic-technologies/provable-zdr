import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Rows
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeMemcpy
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Malloc

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Memcpy

open Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 100000
set_option maxHeartbeats 70000000

theorem rows : Rows ⟨Img.Fn.memcpy.fn, Img.place_memcpy⟩ :=
  ⟨Llama2c.Main.BuildTokenizerSampler.WriteForms.memcpy, decodeMemcpy, by decide +kernel⟩

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCode.Memcpy
