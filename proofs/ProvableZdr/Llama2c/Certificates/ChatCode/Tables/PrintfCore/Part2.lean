import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Img.Fn.printf_core.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part2
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b50 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 50 (Fn.printf_core.instrs_b50 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b51 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 51 (Fn.printf_core.instrs_b51 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b52 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 52 (Fn.printf_core.instrs_b52 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b53 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 53 (Fn.printf_core.instrs_b53 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_call_edge 4 Fn.printf_core.t_b53 place_printf_core slots 55

theorem b54 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 54 (Fn.printf_core.instrs_b54 place_printf_core) := by
  intro _ live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.printf_core.instrs_b54 place_printf_core).map) live |>.elim

theorem b55 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 55 (Fn.printf_core.instrs_b55 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b56 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 56 (Fn.printf_core.instrs_b56 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b57 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 57 (Fn.printf_core.instrs_b57 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b58 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 58 (Fn.printf_core.instrs_b58 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b59 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 59 (Fn.printf_core.instrs_b59 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b60 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 60 (Fn.printf_core.instrs_b60 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b61 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 61 (Fn.printf_core.instrs_b61 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b62 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 62 (Fn.printf_core.instrs_b62 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b63 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 63 (Fn.printf_core.instrs_b63 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b64 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 64 (Fn.printf_core.instrs_b64 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b65 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 65 (Fn.printf_core.instrs_b65 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b66 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 66 (Fn.printf_core.instrs_b66 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b67 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 67 (Fn.printf_core.instrs_b67 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b68 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 68 (Fn.printf_core.instrs_b68 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b69 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 69 (Fn.printf_core.instrs_b69 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b70 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 70 (Fn.printf_core.instrs_b70 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b71 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 71 (Fn.printf_core.instrs_b71 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b72 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 72 (Fn.printf_core.instrs_b72 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b73 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 73 (Fn.printf_core.instrs_b73 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b74 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 74 (Fn.printf_core.instrs_b74 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b75 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 75 (Fn.printf_core.instrs_b75 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b76 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 76 (Fn.printf_core.instrs_b76 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b77 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 77 (Fn.printf_core.instrs_b77 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b78 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 78 (Fn.printf_core.instrs_b78 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b79 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 79 (Fn.printf_core.instrs_b79 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b80 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 80 (Fn.printf_core.instrs_b80 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b81 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 81 (Fn.printf_core.instrs_b81 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b82 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 82 (Fn.printf_core.instrs_b82 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b83 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 83 (Fn.printf_core.instrs_b83 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b84 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 84 (Fn.printf_core.instrs_b84 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b85 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 85 (Fn.printf_core.instrs_b85 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b86 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 86 (Fn.printf_core.instrs_b86 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b87 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 87 (Fn.printf_core.instrs_b87 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b88 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 88 (Fn.printf_core.instrs_b88 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b89 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 89 (Fn.printf_core.instrs_b89 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b90 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 90 (Fn.printf_core.instrs_b90 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b91 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 91 (Fn.printf_core.instrs_b91 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b92 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 92 (Fn.printf_core.instrs_b92 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b93 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 93 (Fn.printf_core.instrs_b93 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b94 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 94 (Fn.printf_core.instrs_b94 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b95 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 95 (Fn.printf_core.instrs_b95 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b96 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 96 (Fn.printf_core.instrs_b96 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b97 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 97 (Fn.printf_core.instrs_b97 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b98 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 98 (Fn.printf_core.instrs_b98 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b99 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 99 (Fn.printf_core.instrs_b99 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part2
