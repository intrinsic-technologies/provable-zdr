import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct___floatscan_part2 : chatTableTail ⟨Fn.__floatscan.fn, place___floatscan⟩ 300 = true := by check_chat_tail

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
