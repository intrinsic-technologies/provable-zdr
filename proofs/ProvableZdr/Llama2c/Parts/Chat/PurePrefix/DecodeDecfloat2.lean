import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_decfloat_part2 : chatTableTail ⟨Fn.decfloat.fn, place_decfloat⟩ 320 = true := by check_chat_tail

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
