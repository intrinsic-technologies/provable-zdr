import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

namespace ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem decodeFmodeflags : table ⟨Fn.__fmodeflags.fn, place___fmodeflags⟩ = true := by check_decodes

end ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode
