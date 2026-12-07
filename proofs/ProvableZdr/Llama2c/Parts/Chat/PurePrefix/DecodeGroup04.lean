import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct___libc_realloc : chatTable ⟨Fn.__libc_realloc.fn, place___libc_realloc⟩ = true := by check_chat_decodes
theorem ct_powf : chatTable ⟨Fn.powf.fn, place_powf⟩ = true := by check_chat_decodes
theorem ct___towrite : chatTable ⟨Fn.__towrite.fn, place___towrite⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
