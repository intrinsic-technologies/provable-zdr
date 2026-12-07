import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.chat.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat.Part1
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b0 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 0 (Fn.chat.instrs_b0 place_chat) := by
  chat_stack_block_ext [0, 8, 16, 16, 24, 24, 32, 32, 40] ends chat_push_edge 69 Fn.chat.t_b0 place_chat slots 71

theorem b1 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 1 (Fn.chat.instrs_b1 place_chat) := by
  chat_stack_block_ext [48, 48, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 57 Fn.chat.t_b1 place_chat slots 65

theorem b2 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 2 (Fn.chat.instrs_b2 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b3 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 3 (Fn.chat.instrs_b3 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b4 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 4 (Fn.chat.instrs_b4 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b4 place_chat slots 61

theorem b5 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 5 (Fn.chat.instrs_b5 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b6 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 6 (Fn.chat.instrs_b6 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b6 place_chat slots 62

theorem b7 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 7 (Fn.chat.instrs_b7 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b8 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 8 (Fn.chat.instrs_b8 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b8 place_chat slots 73

theorem b9 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 9 (Fn.chat.instrs_b9 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b9 place_chat slots 71

theorem b10 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 10 (Fn.chat.instrs_b10 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b10 place_chat slots 59

theorem b11 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 11 (Fn.chat.instrs_b11 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b12 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 12 (Fn.chat.instrs_b12 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b13 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 13 (Fn.chat.instrs_b13 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b13 place_chat slots 65

theorem b14 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 14 (Fn.chat.instrs_b14 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b15 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 15 (Fn.chat.instrs_b15 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b16 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 16 (Fn.chat.instrs_b16 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b17 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 17 (Fn.chat.instrs_b17 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b18 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 18 (Fn.chat.instrs_b18 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b19 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 19 (Fn.chat.instrs_b19 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b20 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 20 (Fn.chat.instrs_b20 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b21 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 21 (Fn.chat.instrs_b21 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b21 place_chat slots 59

theorem b22 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 22 (Fn.chat.instrs_b22 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b23 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 23 (Fn.chat.instrs_b23 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b24 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 24 (Fn.chat.instrs_b24 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b25 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 25 (Fn.chat.instrs_b25 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b25 place_chat slots 61

theorem b26 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 26 (Fn.chat.instrs_b26 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b26 place_chat slots 61

theorem b27 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 27 (Fn.chat.instrs_b27 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b28 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 28 (Fn.chat.instrs_b28 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b28 place_chat slots 59

theorem b29 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 29 (Fn.chat.instrs_b29 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b30 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 30 (Fn.chat.instrs_b30 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b30 place_chat slots 71

theorem b31 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 31 (Fn.chat.instrs_b31 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b31 place_chat slots 69

theorem b32 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 32 (Fn.chat.instrs_b32 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b32 place_chat slots 59

theorem b33 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 33 (Fn.chat.instrs_b33 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b34 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 34 (Fn.chat.instrs_b34 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b35 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 35 (Fn.chat.instrs_b35 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b36 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 36 (Fn.chat.instrs_b36 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b36 place_chat slots 67

theorem b37 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 37 (Fn.chat.instrs_b37 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b38 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 38 (Fn.chat.instrs_b38 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b39 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 39 (Fn.chat.instrs_b39 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b40 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 40 (Fn.chat.instrs_b40 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b41 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 41 (Fn.chat.instrs_b41 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b42 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 42 (Fn.chat.instrs_b42 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b43 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 43 (Fn.chat.instrs_b43 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b44 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 44 (Fn.chat.instrs_b44 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b44 place_chat slots 59

theorem b45 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 45 (Fn.chat.instrs_b45 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b46 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 46 (Fn.chat.instrs_b46 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_call_edge 4 Fn.chat.t_b46 place_chat slots 57

theorem b47 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 47 (Fn.chat.instrs_b47 place_chat) := by
  chat_stack_block_ext [2376, 2376, 48, 40, 32, 24, 16, 8, 0] ends chat_neutral_edge 75

theorem b48 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 48 (Fn.chat.instrs_b48 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_call_edge 4 Fn.chat.t_b48 place_chat slots 57

theorem b49 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 49 (Fn.chat.instrs_b49 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat.Part1
