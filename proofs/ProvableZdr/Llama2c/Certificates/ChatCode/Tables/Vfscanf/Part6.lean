import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vfscanf.Part6
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b250 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 250 (Fn.vfscanf.instrs_b250 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b251 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 251 (Fn.vfscanf.instrs_b251 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b252 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 252 (Fn.vfscanf.instrs_b252 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b253 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 253 (Fn.vfscanf.instrs_b253 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b254 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 254 (Fn.vfscanf.instrs_b254 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b255 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 255 (Fn.vfscanf.instrs_b255 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_call_edge 4 Fn.vfscanf.t_b255 place_vfscanf slots 61

theorem b256 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 256 (Fn.vfscanf.instrs_b256 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_neutral_edge 4

theorem b257 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 257 (Fn.vfscanf.instrs_b257 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b258 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 258 (Fn.vfscanf.instrs_b258 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408] ends chat_neutral_edge 4

theorem b259 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 259 (Fn.vfscanf.instrs_b259 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b260 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 260 (Fn.vfscanf.instrs_b260 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b261 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 261 (Fn.vfscanf.instrs_b261 place_vfscanf) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.vfscanf.instrs_b261 place_vfscanf).map) live |>.elim

theorem b262 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 262 (Fn.vfscanf.instrs_b262 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b263 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 263 (Fn.vfscanf.instrs_b263 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_cut_edge 4 Fn.vfscanf.t_b263 place_vfscanf

theorem b264 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 264 (Fn.vfscanf.instrs_b264 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b265 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 265 (Fn.vfscanf.instrs_b265 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_cut_edge 4 Fn.vfscanf.t_b265 place_vfscanf

theorem b266 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 266 (Fn.vfscanf.instrs_b266 place_vfscanf) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.vfscanf.instrs_b266 place_vfscanf).map) live |>.elim

theorem b267 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 267 (Fn.vfscanf.instrs_b267 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b268 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 268 (Fn.vfscanf.instrs_b268 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408] ends chat_neutral_edge 4

theorem b269 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 269 (Fn.vfscanf.instrs_b269 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408] ends chat_neutral_edge 4

theorem b270 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 270 (Fn.vfscanf.instrs_b270 place_vfscanf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

theorem b271 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 271 (Fn.vfscanf.instrs_b271 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_neutral_edge 4

theorem b272 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 272 (Fn.vfscanf.instrs_b272 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b273 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 273 (Fn.vfscanf.instrs_b273 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b274 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 274 (Fn.vfscanf.instrs_b274 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_call_edge 4 Fn.vfscanf.t_b274 place_vfscanf slots 57

theorem b275 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 275 (Fn.vfscanf.instrs_b275 place_vfscanf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

theorem b276 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 276 (Fn.vfscanf.instrs_b276 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b277 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 277 (Fn.vfscanf.instrs_b277 place_vfscanf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

theorem b278 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 278 (Fn.vfscanf.instrs_b278 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_call_edge 4 Fn.vfscanf.t_b278 place_vfscanf slots 61

theorem b279 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 279 (Fn.vfscanf.instrs_b279 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b280 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 280 (Fn.vfscanf.instrs_b280 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b281 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 281 (Fn.vfscanf.instrs_b281 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_neutral_edge 4

theorem b282 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 282 (Fn.vfscanf.instrs_b282 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408] ends chat_neutral_edge 4

theorem b283 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 283 (Fn.vfscanf.instrs_b283 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b284 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 284 (Fn.vfscanf.instrs_b284 place_vfscanf) := by
  chat_stack_block_ext [408, 408] ends chat_neutral_edge 4

theorem b285 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 285 (Fn.vfscanf.instrs_b285 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408] ends chat_call_edge 4 Fn.vfscanf.t_b285 place_vfscanf slots 63

theorem b286 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 286 (Fn.vfscanf.instrs_b286 place_vfscanf) := by
  chat_stack_block_ext [408, 408, 408, 408, 408] ends chat_neutral_edge 4

theorem b287 : BlockCertificateExt (Fn.vfscanf.ir place_vfscanf) "vfscanf" 287 (Fn.vfscanf.instrs_b287 place_vfscanf) := by
  chat_stack_block_ext [408] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Vfscanf.Part6
