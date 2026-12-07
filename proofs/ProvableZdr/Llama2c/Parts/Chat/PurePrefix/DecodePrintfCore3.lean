import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_printf_core_part3 : chatTableSlice ⟨Fn.printf_core.fn, place_printf_core⟩ 1100 550 = true := by check_chat_slice

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
