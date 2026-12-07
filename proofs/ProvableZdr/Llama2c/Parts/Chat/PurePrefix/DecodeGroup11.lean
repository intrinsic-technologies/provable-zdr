import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct___ofl_lock : chatTable ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ = true := by check_chat_decodes
theorem ct_strerror : chatTable ⟨Fn.strerror.fn, place_strerror⟩ = true := by check_chat_decodes
theorem ct_sqrtf : chatTable ⟨Fn.sqrtf.fn, place_sqrtf⟩ = true := by check_chat_decodes
theorem ct_realloc : chatTable ⟨Fn.realloc.fn, place_realloc⟩ = true := by check_chat_decodes
theorem ct_qsort : chatTable ⟨Fn.qsort.fn, place_qsort⟩ = true := by check_chat_decodes
theorem ct_compare_tokens : chatTable ⟨Fn.compare_tokens.fn, place_compare_tokens⟩ = true := by check_chat_decodes
theorem ct___ofl_unlock : chatTable ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ = true := by check_chat_decodes
theorem ct___math_uflowf : chatTable ⟨Fn.__math_uflowf.fn, place___math_uflowf⟩ = true := by check_chat_decodes
theorem ct___math_oflowf : chatTable ⟨Fn.__math_oflowf.fn, place___math_oflowf⟩ = true := by check_chat_decodes
theorem ct___math_invalidf : chatTable ⟨Fn.__math_invalidf.fn, place___math_invalidf⟩ = true := by check_chat_decodes
theorem ct___lctrans_impl : chatTable ⟨Fn.__lctrans_impl.fn, place___lctrans_impl⟩ = true := by check_chat_decodes
theorem ct___lctrans : chatTable ⟨Fn.__lctrans.fn, place___lctrans⟩ = true := by check_chat_decodes
theorem ct___funcs_on_exit : chatTable ⟨Fn.__funcs_on_exit.fn, place___funcs_on_exit⟩ = true := by check_chat_decodes
theorem ct__Exit : chatTable ⟨Fn._Exit.fn, place__Exit⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
