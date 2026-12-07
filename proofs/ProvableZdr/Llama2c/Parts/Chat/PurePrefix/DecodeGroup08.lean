import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_fflush : chatTable ⟨Fn.fflush.fn, place_fflush⟩ = true := by check_chat_decodes
theorem ct_sample_topp : chatTable ⟨Fn.sample_topp.fn, place_sample_topp⟩ = true := by check_chat_decodes
theorem ct_quantize : chatTable ⟨Fn.quantize.fn, place_quantize⟩ = true := by check_chat_decodes
theorem ct_mbrtowc : chatTable ⟨Fn.mbrtowc.fn, place_mbrtowc⟩ = true := by check_chat_decodes
theorem ct_wcrtomb : chatTable ⟨Fn.wcrtomb.fn, place_wcrtomb⟩ = true := by check_chat_decodes
theorem ct___rem_pio2f : chatTable ⟨Fn.__rem_pio2f.fn, place___rem_pio2f⟩ = true := by check_chat_decodes
theorem ct_strcpy : chatTable ⟨Fn.strcpy.fn, place_strcpy⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
