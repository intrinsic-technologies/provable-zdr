import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.decfloat.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Decfloat.Part5
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b200 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 200 (Fn.decfloat.instrs_b200 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b200 place_decfloat).map) live |>.elim

theorem b201 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 201 (Fn.decfloat.instrs_b201 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b201 place_decfloat).map) live |>.elim

theorem b202 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 202 (Fn.decfloat.instrs_b202 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b202 place_decfloat).map) live |>.elim

theorem b203 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 203 (Fn.decfloat.instrs_b203 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b203 place_decfloat).map) live |>.elim

theorem b204 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 204 (Fn.decfloat.instrs_b204 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b204 place_decfloat).map) live |>.elim

theorem b205 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 205 (Fn.decfloat.instrs_b205 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b206 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 206 (Fn.decfloat.instrs_b206 place_decfloat) := by
  chat_stack_block_ext [8344] ends chat_neutral_edge 4

theorem b207 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 207 (Fn.decfloat.instrs_b207 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b207 place_decfloat).map) live |>.elim

theorem b208 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 208 (Fn.decfloat.instrs_b208 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b209 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 209 (Fn.decfloat.instrs_b209 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b210 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 210 (Fn.decfloat.instrs_b210 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Decfloat.Part5
