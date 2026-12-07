import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.chat.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat.Part3
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b100 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 100 (Fn.chat.instrs_b100 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b101 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 101 (Fn.chat.instrs_b101 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b101 place_chat slots 78

theorem b102 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 102 (Fn.chat.instrs_b102 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b103 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 103 (Fn.chat.instrs_b103 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b104 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 104 (Fn.chat.instrs_b104 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b105 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 105 (Fn.chat.instrs_b105 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b106 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 106 (Fn.chat.instrs_b106 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b107 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 107 (Fn.chat.instrs_b107 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b107 place_chat slots 61

theorem b108 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 108 (Fn.chat.instrs_b108 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b108 place_chat slots 64

theorem b109 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 109 (Fn.chat.instrs_b109 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b110 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 110 (Fn.chat.instrs_b110 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b110 place_chat slots 59

theorem b111 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 111 (Fn.chat.instrs_b111 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b112 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 112 (Fn.chat.instrs_b112 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b113 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 113 (Fn.chat.instrs_b113 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat.Part3
