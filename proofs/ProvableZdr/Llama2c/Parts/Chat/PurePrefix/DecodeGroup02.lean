import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_chat : chatTable ⟨Fn.chat.fn, place_chat⟩ = true := by check_chat_decodes
theorem ct_fgets : chatTable ⟨Fn.fgets.fn, place_fgets⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
