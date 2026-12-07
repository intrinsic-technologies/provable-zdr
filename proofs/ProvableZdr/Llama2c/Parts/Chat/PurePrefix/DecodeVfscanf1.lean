import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_vfscanf_part1 : chatTableSlice ⟨Fn.vfscanf.fn, place_vfscanf⟩ 0 440 = true := by check_chat_slice

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
