import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct___rem_pio2_large : chatTable ⟨Fn.__rem_pio2_large.fn, place___rem_pio2_large⟩ = true := by check_chat_decodes
theorem ct_wctomb : chatTable ⟨Fn.wctomb.fn, place_wctomb⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
