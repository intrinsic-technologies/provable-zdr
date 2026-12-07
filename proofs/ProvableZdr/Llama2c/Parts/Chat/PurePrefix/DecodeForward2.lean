import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_forward_part2 : chatTableSlice ⟨Fn.forward.fn, place_forward⟩ 460 460 = true := by check_chat_slice

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
