import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Img.Fn.printf_core.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part3
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b100 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 100 (Fn.printf_core.instrs_b100 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b101 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 101 (Fn.printf_core.instrs_b101 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b102 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 102 (Fn.printf_core.instrs_b102 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b103 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 103 (Fn.printf_core.instrs_b103 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b104 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 104 (Fn.printf_core.instrs_b104 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b105 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 105 (Fn.printf_core.instrs_b105 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b106 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 106 (Fn.printf_core.instrs_b106 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b107 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 107 (Fn.printf_core.instrs_b107 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b107 place_printf_core slots 60

theorem b108 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 108 (Fn.printf_core.instrs_b108 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b109 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 109 (Fn.printf_core.instrs_b109 place_printf_core) := by
  intro _ live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.printf_core.instrs_b109 place_printf_core).map) live |>.elim

theorem b110 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 110 (Fn.printf_core.instrs_b110 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b111 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 111 (Fn.printf_core.instrs_b111 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b112 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 112 (Fn.printf_core.instrs_b112 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b113 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 113 (Fn.printf_core.instrs_b113 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b114 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 114 (Fn.printf_core.instrs_b114 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b115 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 115 (Fn.printf_core.instrs_b115 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b116 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 116 (Fn.printf_core.instrs_b116 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b117 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 117 (Fn.printf_core.instrs_b117 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b117 place_printf_core slots 61

theorem b118 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 118 (Fn.printf_core.instrs_b118 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b119 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 119 (Fn.printf_core.instrs_b119 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b120 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 120 (Fn.printf_core.instrs_b120 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b121 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 121 (Fn.printf_core.instrs_b121 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b122 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 122 (Fn.printf_core.instrs_b122 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b123 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 123 (Fn.printf_core.instrs_b123 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b124 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 124 (Fn.printf_core.instrs_b124 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b125 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 125 (Fn.printf_core.instrs_b125 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b126 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 126 (Fn.printf_core.instrs_b126 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b127 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 127 (Fn.printf_core.instrs_b127 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b128 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 128 (Fn.printf_core.instrs_b128 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b129 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 129 (Fn.printf_core.instrs_b129 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b130 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 130 (Fn.printf_core.instrs_b130 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b131 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 131 (Fn.printf_core.instrs_b131 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b132 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 132 (Fn.printf_core.instrs_b132 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b133 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 133 (Fn.printf_core.instrs_b133 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b134 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 134 (Fn.printf_core.instrs_b134 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b135 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 135 (Fn.printf_core.instrs_b135 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b136 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 136 (Fn.printf_core.instrs_b136 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b137 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 137 (Fn.printf_core.instrs_b137 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b138 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 138 (Fn.printf_core.instrs_b138 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b139 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 139 (Fn.printf_core.instrs_b139 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b140 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 140 (Fn.printf_core.instrs_b140 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b141 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 141 (Fn.printf_core.instrs_b141 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b142 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 142 (Fn.printf_core.instrs_b142 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b143 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 143 (Fn.printf_core.instrs_b143 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b144 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 144 (Fn.printf_core.instrs_b144 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b145 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 145 (Fn.printf_core.instrs_b145 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b146 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 146 (Fn.printf_core.instrs_b146 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b147 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 147 (Fn.printf_core.instrs_b147 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b148 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 148 (Fn.printf_core.instrs_b148 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b149 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 149 (Fn.printf_core.instrs_b149 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part3
