import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_sift : chatTable ⟨Fn.sift.fn, place_sift⟩ = true := by check_chat_decodes
theorem ct___fwritex : chatTable ⟨Fn.__fwritex.fn, place___fwritex⟩ = true := by check_chat_decodes
theorem ct_expf : chatTable ⟨Fn.expf.fn, place_expf⟩ = true := by check_chat_decodes
theorem ct___shgetc : chatTable ⟨Fn.__shgetc.fn, place___shgetc⟩ = true := by check_chat_decodes
theorem ct_arg_n : chatTable ⟨Fn.arg_n.fn, place_arg_n⟩ = true := by check_chat_decodes
theorem ct_pad_part_0 : chatTable ⟨Fn.pad_part_0.fn, place_pad_part_0⟩ = true := by check_chat_decodes
theorem ct_locking_putc_constprop_0 : chatTable ⟨Fn.locking_putc_constprop_0.fn, place_locking_putc_constprop_0⟩ = true := by check_chat_decodes
theorem ct_cycle : chatTable ⟨Fn.cycle.fn, place_cycle⟩ = true := by check_chat_decodes
theorem ct_bsearch : chatTable ⟨Fn.bsearch.fn, place_bsearch⟩ = true := by check_chat_decodes
theorem ct_floor : chatTable ⟨Fn.floor.fn, place_floor⟩ = true := by check_chat_decodes
theorem ct_scalbn : chatTable ⟨Fn.scalbn.fn, place_scalbn⟩ = true := by check_chat_decodes

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
