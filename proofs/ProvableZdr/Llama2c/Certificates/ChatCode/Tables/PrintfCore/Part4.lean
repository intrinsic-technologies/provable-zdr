import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt
import ProvableZdr.Llama2c.Img.Fn.printf_core.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part4
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b150 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 150 (Fn.printf_core.instrs_b150 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b151 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 151 (Fn.printf_core.instrs_b151 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b152 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 152 (Fn.printf_core.instrs_b152 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b153 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 153 (Fn.printf_core.instrs_b153 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b154 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 154 (Fn.printf_core.instrs_b154 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b155 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 155 (Fn.printf_core.instrs_b155 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b156 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 156 (Fn.printf_core.instrs_b156 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b157 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 157 (Fn.printf_core.instrs_b157 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b158 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 158 (Fn.printf_core.instrs_b158 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b159 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 159 (Fn.printf_core.instrs_b159 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b160 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 160 (Fn.printf_core.instrs_b160 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b161 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 161 (Fn.printf_core.instrs_b161 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b161 place_printf_core slots 57

theorem b162 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 162 (Fn.printf_core.instrs_b162 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_call_edge 4 Fn.printf_core.t_b162 place_printf_core slots 57

theorem b163 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 163 (Fn.printf_core.instrs_b163 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b164 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 164 (Fn.printf_core.instrs_b164 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b165 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 165 (Fn.printf_core.instrs_b165 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b165 place_printf_core slots 61

theorem b166 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 166 (Fn.printf_core.instrs_b166 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b167 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 167 (Fn.printf_core.instrs_b167 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b168 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 168 (Fn.printf_core.instrs_b168 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b169 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 169 (Fn.printf_core.instrs_b169 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b170 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 170 (Fn.printf_core.instrs_b170 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b170 place_printf_core slots 61

theorem b171 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 171 (Fn.printf_core.instrs_b171 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b172 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 172 (Fn.printf_core.instrs_b172 place_printf_core) := by
  intro _
  chat_stack_block_ext [328] ends chat_neutral_edge 4

theorem b173 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 173 (Fn.printf_core.instrs_b173 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b174 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 174 (Fn.printf_core.instrs_b174 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b175 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 175 (Fn.printf_core.instrs_b175 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b176 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 176 (Fn.printf_core.instrs_b176 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b177 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 177 (Fn.printf_core.instrs_b177 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b178 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 178 (Fn.printf_core.instrs_b178 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b179 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 179 (Fn.printf_core.instrs_b179 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b180 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 180 (Fn.printf_core.instrs_b180 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b181 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 181 (Fn.printf_core.instrs_b181 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328] ends chat_neutral_edge 4

theorem b182 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 182 (Fn.printf_core.instrs_b182 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b182 place_printf_core slots 62

theorem b183 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 183 (Fn.printf_core.instrs_b183 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b184 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 184 (Fn.printf_core.instrs_b184 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b185 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 185 (Fn.printf_core.instrs_b185 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b185 place_printf_core slots 61

theorem b186 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 186 (Fn.printf_core.instrs_b186 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b187 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 187 (Fn.printf_core.instrs_b187 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b187 place_printf_core slots 63

theorem b188 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 188 (Fn.printf_core.instrs_b188 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b189 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 189 (Fn.printf_core.instrs_b189 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b190 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 190 (Fn.printf_core.instrs_b190 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328] ends chat_neutral_edge 4

theorem b191 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 191 (Fn.printf_core.instrs_b191 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b192 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 192 (Fn.printf_core.instrs_b192 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328, 328] ends chat_call_edge 4 Fn.printf_core.t_b192 place_printf_core slots 65

theorem b193 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 193 (Fn.printf_core.instrs_b193 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328] ends chat_neutral_edge 4

theorem b194 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 194 (Fn.printf_core.instrs_b194 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b195 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 195 (Fn.printf_core.instrs_b195 place_printf_core) := by
  intro _ live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.printf_core.instrs_b195 place_printf_core).map) live |>.elim

theorem b530 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 530 (Fn.printf_core.instrs_b530 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b531 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 531 (Fn.printf_core.instrs_b531 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b532 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 532 (Fn.printf_core.instrs_b532 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328] ends chat_neutral_edge 4

theorem b533 : BlockCertificateReach (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") "printf_core" 533 (Fn.printf_core.instrs_b533 place_printf_core) := by
  intro _
  chat_stack_block_ext [328, 328, 328, 328, 328, 328] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.PrintfCore.Part4
