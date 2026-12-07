import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward.Part5
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b200 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 200 (Fn.forward.instrs_b200 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b201 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 201 (Fn.forward.instrs_b201 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b202 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 202 (Fn.forward.instrs_b202 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b203 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 203 (Fn.forward.instrs_b203 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b204 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 204 (Fn.forward.instrs_b204 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b205 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 205 (Fn.forward.instrs_b205 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b206 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 206 (Fn.forward.instrs_b206 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b206 place_forward slots 65

theorem b207 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 207 (Fn.forward.instrs_b207 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b207 place_forward slots 69

theorem b208 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 208 (Fn.forward.instrs_b208 place_forward) := by
  chat_stack_block_ext [360, 48, 48, 40, 32, 24, 16, 8, 0] ends chat_return_edge 75 Fn.forward.t_b208 place_forward slots 78

theorem b209 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 209 (Fn.forward.instrs_b209 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b210 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 210 (Fn.forward.instrs_b210 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b211 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 211 (Fn.forward.instrs_b211 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b212 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 212 (Fn.forward.instrs_b212 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b213 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 213 (Fn.forward.instrs_b213 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b214 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 214 (Fn.forward.instrs_b214 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b215 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 215 (Fn.forward.instrs_b215 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b216 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 216 (Fn.forward.instrs_b216 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b217 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 217 (Fn.forward.instrs_b217 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_call_edge 4 Fn.forward.t_b217 place_forward slots 56

theorem b218 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 218 (Fn.forward.instrs_b218 place_forward) := by
  chat_stack_block_ext [360, 360] ends chat_neutral_edge 4

theorem b219 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 219 (Fn.forward.instrs_b219 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b220 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 220 (Fn.forward.instrs_b220 place_forward) := by
  chat_stack_block_ext [360] ends chat_neutral_edge 4

theorem b221 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 221 (Fn.forward.instrs_b221 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360] ends chat_neutral_edge 4

theorem b222 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 222 (Fn.forward.instrs_b222 place_forward) := by
  chat_stack_block_ext [360] ends chat_neutral_edge 4

theorem b223 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 223 (Fn.forward.instrs_b223 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b224 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 224 (Fn.forward.instrs_b224 place_forward) := by
  chat_stack_block_ext [360] ends chat_neutral_edge 4

theorem b225 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 225 (Fn.forward.instrs_b225 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b226 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 226 (Fn.forward.instrs_b226 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b227 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 227 (Fn.forward.instrs_b227 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b228 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 228 (Fn.forward.instrs_b228 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b229 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 229 (Fn.forward.instrs_b229 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

theorem b230 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 230 (Fn.forward.instrs_b230 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360] ends chat_call_edge 4 Fn.forward.t_b230 place_forward slots 60

theorem b231 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 231 (Fn.forward.instrs_b231 place_forward) := by
  chat_stack_block_ext [360, 360, 360, 360, 360, 360, 360, 360] ends chat_neutral_edge 4

theorem b232 : BlockCertificateExt (Fn.forward.ir place_forward) "forward" 232 (Fn.forward.instrs_b232 place_forward) := by
  chat_stack_block_ext [360, 360, 360] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Forward.Part5
