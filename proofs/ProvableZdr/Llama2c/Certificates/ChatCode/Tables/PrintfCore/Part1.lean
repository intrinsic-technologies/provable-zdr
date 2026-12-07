import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Img.Fn.printf_core.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part1
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b0 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 0 (Fn.printf_core.instrs_b0 place_printf_core) := by
  intro _
  chat_stack_block_ext [0, 8, 8, 16, 16, 24, 24, 32, 40] ends chat_push_edge 69 Fn.printf_core.t_b0 place_printf_core slots 71

theorem b1 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 1 (Fn.printf_core.instrs_b1 place_printf_core) := by
  intro _
  chat_stack_block_ext [48, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 55

theorem b2 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 2 (Fn.printf_core.instrs_b2 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b3 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 3 (Fn.printf_core.instrs_b3 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b4 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 4 (Fn.printf_core.instrs_b4 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b5 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 5 (Fn.printf_core.instrs_b5 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b6 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 6 (Fn.printf_core.instrs_b6 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b7 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 7 (Fn.printf_core.instrs_b7 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b8 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 8 (Fn.printf_core.instrs_b8 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b9 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 9 (Fn.printf_core.instrs_b9 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b10 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 10 (Fn.printf_core.instrs_b10 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b11 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 11 (Fn.printf_core.instrs_b11 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b12 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 12 (Fn.printf_core.instrs_b12 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b13 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 13 (Fn.printf_core.instrs_b13 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b14 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 14 (Fn.printf_core.instrs_b14 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b15 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 15 (Fn.printf_core.instrs_b15 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b16 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 16 (Fn.printf_core.instrs_b16 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b17 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 17 (Fn.printf_core.instrs_b17 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b18 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 18 (Fn.printf_core.instrs_b18 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b18 place_printf_core slots 62

theorem b19 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 19 (Fn.printf_core.instrs_b19 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b20 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 20 (Fn.printf_core.instrs_b20 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b21 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 21 (Fn.printf_core.instrs_b21 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b22 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 22 (Fn.printf_core.instrs_b22 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b23 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 23 (Fn.printf_core.instrs_b23 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b24 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 24 (Fn.printf_core.instrs_b24 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b25 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 25 (Fn.printf_core.instrs_b25 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b26 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 26 (Fn.printf_core.instrs_b26 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b27 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 27 (Fn.printf_core.instrs_b27 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b28 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 28 (Fn.printf_core.instrs_b28 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b29 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 29 (Fn.printf_core.instrs_b29 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b30 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 30 (Fn.printf_core.instrs_b30 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b31 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 31 (Fn.printf_core.instrs_b31 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b32 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 32 (Fn.printf_core.instrs_b32 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b33 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 33 (Fn.printf_core.instrs_b33 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b34 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 34 (Fn.printf_core.instrs_b34 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b35 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 35 (Fn.printf_core.instrs_b35 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b36 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 36 (Fn.printf_core.instrs_b36 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b37 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 37 (Fn.printf_core.instrs_b37 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b38 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 38 (Fn.printf_core.instrs_b38 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b39 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 39 (Fn.printf_core.instrs_b39 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b40 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 40 (Fn.printf_core.instrs_b40 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b41 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 41 (Fn.printf_core.instrs_b41 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b42 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 42 (Fn.printf_core.instrs_b42 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b43 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 43 (Fn.printf_core.instrs_b43 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b44 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 44 (Fn.printf_core.instrs_b44 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b45 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 45 (Fn.printf_core.instrs_b45 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b46 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 46 (Fn.printf_core.instrs_b46 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b47 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 47 (Fn.printf_core.instrs_b47 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b48 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 48 (Fn.printf_core.instrs_b48 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b49 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 49 (Fn.printf_core.instrs_b49 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part1
