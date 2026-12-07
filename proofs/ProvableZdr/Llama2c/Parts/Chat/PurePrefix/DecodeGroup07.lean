import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_trinkle : chatTable ⟨Fn.trinkle.fn, place_trinkle⟩ = true := by check_chat_decodes
theorem ct_pop_arg : chatTable ⟨Fn.pop_arg.fn, place_pop_arg⟩ = true := by check_chat_decodes
theorem ct_scanexp : chatTable ⟨Fn.scanexp.fn, place_scanexp⟩ = true := by check_chat_decodes
theorem ct_vfprintf : chatTable ⟨Fn.vfprintf.fn, place_vfprintf⟩ = true := by check_chat_decodes
theorem ct_strnlen : chatTable ⟨Fn.strnlen.fn, place_strnlen⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
