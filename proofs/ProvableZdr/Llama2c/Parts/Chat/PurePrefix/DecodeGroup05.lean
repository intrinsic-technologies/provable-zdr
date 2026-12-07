import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_matmul : chatTable ⟨Fn.matmul.fn, place_matmul⟩ = true := by check_chat_decodes
theorem ct_encode : chatTable ⟨Fn.encode.fn, place_encode⟩ = true := by check_chat_decodes
theorem ct_vsprintf : chatTable ⟨Fn.vsprintf.fn, place_vsprintf⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
