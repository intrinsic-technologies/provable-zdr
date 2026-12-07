import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.chat.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat.Part2
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b50 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 50 (Fn.chat.instrs_b50 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b51 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 51 (Fn.chat.instrs_b51 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b52 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 52 (Fn.chat.instrs_b52 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_call_edge 4 Fn.chat.t_b52 place_chat slots 57

theorem b53 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 53 (Fn.chat.instrs_b53 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b54 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 54 (Fn.chat.instrs_b54 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b55 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 55 (Fn.chat.instrs_b55 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b56 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 56 (Fn.chat.instrs_b56 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b57 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 57 (Fn.chat.instrs_b57 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b58 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 58 (Fn.chat.instrs_b58 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b58 place_chat slots 63

theorem b59 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 59 (Fn.chat.instrs_b59 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b60 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 60 (Fn.chat.instrs_b60 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b61 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 61 (Fn.chat.instrs_b61 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b62 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 62 (Fn.chat.instrs_b62 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b63 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 63 (Fn.chat.instrs_b63 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b64 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 64 (Fn.chat.instrs_b64 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b65 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 65 (Fn.chat.instrs_b65 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b65 place_chat slots 62

theorem b66 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 66 (Fn.chat.instrs_b66 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b67 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 67 (Fn.chat.instrs_b67 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b67 place_chat slots 58

theorem b68 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 68 (Fn.chat.instrs_b68 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b69 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 69 (Fn.chat.instrs_b69 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b70 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 70 (Fn.chat.instrs_b70 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b71 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 71 (Fn.chat.instrs_b71 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b71 place_chat slots 64

theorem b72 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 72 (Fn.chat.instrs_b72 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b73 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 73 (Fn.chat.instrs_b73 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b74 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 74 (Fn.chat.instrs_b74 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b75 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 75 (Fn.chat.instrs_b75 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b76 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 76 (Fn.chat.instrs_b76 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b77 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 77 (Fn.chat.instrs_b77 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b78 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 78 (Fn.chat.instrs_b78 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b78 place_chat slots 61

theorem b79 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 79 (Fn.chat.instrs_b79 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_call_edge 4 Fn.chat.t_b79 place_chat slots 57

theorem b80 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 80 (Fn.chat.instrs_b80 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b81 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 81 (Fn.chat.instrs_b81 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b82 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 82 (Fn.chat.instrs_b82 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b83 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 83 (Fn.chat.instrs_b83 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b84 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 84 (Fn.chat.instrs_b84 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b84 place_chat slots 64

theorem b85 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 85 (Fn.chat.instrs_b85 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b86 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 86 (Fn.chat.instrs_b86 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b87 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 87 (Fn.chat.instrs_b87 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b87 place_chat slots 61

theorem b88 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 88 (Fn.chat.instrs_b88 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b88 place_chat slots 63

theorem b89 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 89 (Fn.chat.instrs_b89 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b90 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 90 (Fn.chat.instrs_b90 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_call_edge 4 Fn.chat.t_b90 place_chat slots 57

theorem b91 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 91 (Fn.chat.instrs_b91 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b92 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 92 (Fn.chat.instrs_b92 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b93 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 93 (Fn.chat.instrs_b93 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

theorem b94 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 94 (Fn.chat.instrs_b94 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376] ends chat_neutral_edge 4

theorem b95 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 95 (Fn.chat.instrs_b95 place_chat) := by
  chat_stack_block_ext [2376] ends chat_neutral_edge 4

theorem b96 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 96 (Fn.chat.instrs_b96 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376] ends chat_call_edge 4 Fn.chat.t_b96 place_chat slots 62

theorem b97 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 97 (Fn.chat.instrs_b97 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b98 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 98 (Fn.chat.instrs_b98 place_chat) := by
  chat_stack_block_ext [2376, 2376, 2376, 2376, 2376, 2376] ends chat_neutral_edge 4

theorem b99 : BlockCertificateExt (Fn.chat.ir place_chat) "chat" 99 (Fn.chat.instrs_b99 place_chat) := by
  chat_stack_block_ext [2376, 2376] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Chat.Part2
