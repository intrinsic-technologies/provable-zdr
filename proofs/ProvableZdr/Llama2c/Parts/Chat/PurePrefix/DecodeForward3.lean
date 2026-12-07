import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_forward_part3 : chatTableTail ⟨Fn.forward.fn, place_forward⟩ 920 = true := by check_chat_tail

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
