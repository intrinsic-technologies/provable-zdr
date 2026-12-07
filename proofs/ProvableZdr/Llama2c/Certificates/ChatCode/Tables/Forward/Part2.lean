import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward.Part2
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b50 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 50 (Fn.forward.instrs_b50 place_forward) := by
  chat_stack_block_ext [360] ends chat_neutral_edge 4

theorem b51 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 51 (Fn.forward.instrs_b51 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b52 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 52 (Fn.forward.instrs_b52 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b53 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 53 (Fn.forward.instrs_b53 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b54 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 54 (Fn.forward.instrs_b54 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b55 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 55 (Fn.forward.instrs_b55 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b56 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 56 (Fn.forward.instrs_b56 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b57 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 57 (Fn.forward.instrs_b57 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b58 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 58 (Fn.forward.instrs_b58 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b59 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 59 (Fn.forward.instrs_b59 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b60 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 60 (Fn.forward.instrs_b60 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b61 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 61 (Fn.forward.instrs_b61 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b62 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 62 (Fn.forward.instrs_b62 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b63 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 63 (Fn.forward.instrs_b63 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b64 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 64 (Fn.forward.instrs_b64 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b65 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 65 (Fn.forward.instrs_b65 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b66 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 66 (Fn.forward.instrs_b66 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b67 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 67 (Fn.forward.instrs_b67 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b68 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 68 (Fn.forward.instrs_b68 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b68 place_forward slots 63

theorem b69 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 69 (Fn.forward.instrs_b69 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b70 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 70 (Fn.forward.instrs_b70 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b71 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 71 (Fn.forward.instrs_b71 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b72 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 72 (Fn.forward.instrs_b72 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b73 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 73 (Fn.forward.instrs_b73 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b74 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 74 (Fn.forward.instrs_b74 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b75 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 75 (Fn.forward.instrs_b75 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b76 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 76 (Fn.forward.instrs_b76 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b77 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 77 (Fn.forward.instrs_b77 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b78 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 78 (Fn.forward.instrs_b78 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b78 place_forward slots 71

theorem b79 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 79 (Fn.forward.instrs_b79 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b80 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 80 (Fn.forward.instrs_b80 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b81 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 81 (Fn.forward.instrs_b81 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b82 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 82 (Fn.forward.instrs_b82 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b83 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 83 (Fn.forward.instrs_b83 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b84 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 84 (Fn.forward.instrs_b84 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b85 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 85 (Fn.forward.instrs_b85 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b86 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 86 (Fn.forward.instrs_b86 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b87 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 87 (Fn.forward.instrs_b87 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b88 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 88 (Fn.forward.instrs_b88 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b89 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 89 (Fn.forward.instrs_b89 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b90 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 90 (Fn.forward.instrs_b90 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b91 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 91 (Fn.forward.instrs_b91 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b92 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 92 (Fn.forward.instrs_b92 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b93 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 93 (Fn.forward.instrs_b93 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b94 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 94 (Fn.forward.instrs_b94 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b95 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 95 (Fn.forward.instrs_b95 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b96 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 96 (Fn.forward.instrs_b96 place_forward) := by
  chat_stack_block_ext [360] ends chat_neutral_edge 4

theorem b97 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 97 (Fn.forward.instrs_b97 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b98 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 98 (Fn.forward.instrs_b98 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b99 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 99 (Fn.forward.instrs_b99 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b99 place_forward slots 64

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward.Part2
