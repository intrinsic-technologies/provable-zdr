import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct___intscan : chatTable ⟨Fn.__intscan.fn, place___intscan⟩ = true := by check_chat_decodes
theorem ct_sincosf : chatTable ⟨Fn.sincosf.fn, place_sincosf⟩ = true := by check_chat_decodes
theorem ct_wrapper_cmp : chatTable ⟨Fn.wrapper_cmp.fn, place_wrapper_cmp⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
