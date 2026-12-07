import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward.Part1
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b0 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 0 (Fn.forward.instrs_b0 place_forward) := by
  chat_stack_block_ext [0, 8, 16, 24, 32, 40, 48, 48, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 69

theorem b1 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 1 (Fn.forward.instrs_b1 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b2 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 2 (Fn.forward.instrs_b2 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b2 place_forward slots 79

theorem b3 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 3 (Fn.forward.instrs_b3 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b4 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 4 (Fn.forward.instrs_b4 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b5 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 5 (Fn.forward.instrs_b5 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b6 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 6 (Fn.forward.instrs_b6 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b7 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 7 (Fn.forward.instrs_b7 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b8 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 8 (Fn.forward.instrs_b8 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b9 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 9 (Fn.forward.instrs_b9 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b10 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 10 (Fn.forward.instrs_b10 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b11 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 11 (Fn.forward.instrs_b11 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b12 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 12 (Fn.forward.instrs_b12 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b13 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 13 (Fn.forward.instrs_b13 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b14 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 14 (Fn.forward.instrs_b14 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b15 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 15 (Fn.forward.instrs_b15 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b16 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 16 (Fn.forward.instrs_b16 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b17 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 17 (Fn.forward.instrs_b17 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b18 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 18 (Fn.forward.instrs_b18 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b19 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 19 (Fn.forward.instrs_b19 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b20 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 20 (Fn.forward.instrs_b20 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b21 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 21 (Fn.forward.instrs_b21 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b22 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 22 (Fn.forward.instrs_b22 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b23 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 23 (Fn.forward.instrs_b23 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b24 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 24 (Fn.forward.instrs_b24 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b25 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 25 (Fn.forward.instrs_b25 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b26 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 26 (Fn.forward.instrs_b26 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b27 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 27 (Fn.forward.instrs_b27 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b27 place_forward slots 64

theorem b28 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 28 (Fn.forward.instrs_b28 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b28 place_forward slots 77

theorem b29 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 29 (Fn.forward.instrs_b29 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b29 place_forward slots 69

theorem b30 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 30 (Fn.forward.instrs_b30 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b30 place_forward slots 67

theorem b31 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 31 (Fn.forward.instrs_b31 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b32 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 32 (Fn.forward.instrs_b32 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b33 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 33 (Fn.forward.instrs_b33 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b33 place_forward slots 72

theorem b34 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 34 (Fn.forward.instrs_b34 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b34 place_forward slots 69

theorem b35 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 35 (Fn.forward.instrs_b35 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b36 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 36 (Fn.forward.instrs_b36 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b37 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 37 (Fn.forward.instrs_b37 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b38 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 38 (Fn.forward.instrs_b38 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b39 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 39 (Fn.forward.instrs_b39 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b40 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 40 (Fn.forward.instrs_b40 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b41 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 41 (Fn.forward.instrs_b41 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b42 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 42 (Fn.forward.instrs_b42 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b42 place_forward slots 70

theorem b43 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 43 (Fn.forward.instrs_b43 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b43 place_forward slots 61

theorem b44 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 44 (Fn.forward.instrs_b44 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b45 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 45 (Fn.forward.instrs_b45 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b46 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 46 (Fn.forward.instrs_b46 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b47 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 47 (Fn.forward.instrs_b47 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b48 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 48 (Fn.forward.instrs_b48 place_forward) := by
  chat_stack_block_ext [360] ends chat_neutral_edge 4

theorem b49 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 49 (Fn.forward.instrs_b49 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward.Part1
