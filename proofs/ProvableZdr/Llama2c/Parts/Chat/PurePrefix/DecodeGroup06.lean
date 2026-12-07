import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct___qsort_r : chatTable ⟨Fn.__qsort_r.fn, place___qsort_r⟩ = true := by check_chat_decodes
theorem ct_sample_part_0 : chatTable ⟨Fn.sample_part_0.fn, place_sample_part_0⟩ = true := by check_chat_decodes
theorem ct_fwrite : chatTable ⟨Fn.fwrite.fn, place_fwrite⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
