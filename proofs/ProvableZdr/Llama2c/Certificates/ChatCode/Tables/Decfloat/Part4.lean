import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.decfloat.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Decfloat.Part4
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem b150 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 150 (Fn.decfloat.instrs_b150 place_decfloat) := by
  intro _ notDead
  exact (notDead (deadBlockExt_of_list (blocks := [150]) (by kernel_rfl) (by decide))).elim

theorem b151 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 151 (Fn.decfloat.instrs_b151 place_decfloat) := by
  chat_stack_block_ext [8360, 8352, 8344] ends chat_neutral_edge 59

theorem b152 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 152 (Fn.decfloat.instrs_b152 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b153 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 153 (Fn.decfloat.instrs_b153 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b154 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 154 (Fn.decfloat.instrs_b154 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b155 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 155 (Fn.decfloat.instrs_b155 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b156 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 156 (Fn.decfloat.instrs_b156 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b157 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 157 (Fn.decfloat.instrs_b157 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b158 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 158 (Fn.decfloat.instrs_b158 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344, 8344, 8344, 8344, 8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b159 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 159 (Fn.decfloat.instrs_b159 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b160 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 160 (Fn.decfloat.instrs_b160 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b161 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 161 (Fn.decfloat.instrs_b161 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b162 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 162 (Fn.decfloat.instrs_b162 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b163 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 163 (Fn.decfloat.instrs_b163 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344] ends chat_neutral_edge 4

theorem b164 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 164 (Fn.decfloat.instrs_b164 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b165 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 165 (Fn.decfloat.instrs_b165 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b166 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 166 (Fn.decfloat.instrs_b166 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b167 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 167 (Fn.decfloat.instrs_b167 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b168 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 168 (Fn.decfloat.instrs_b168 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344] ends chat_neutral_edge 4

theorem b169 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 169 (Fn.decfloat.instrs_b169 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b170 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 170 (Fn.decfloat.instrs_b170 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b171 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 171 (Fn.decfloat.instrs_b171 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b172 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 172 (Fn.decfloat.instrs_b172 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b173 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 173 (Fn.decfloat.instrs_b173 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b174 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 174 (Fn.decfloat.instrs_b174 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344] ends chat_neutral_edge 4

theorem b175 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 175 (Fn.decfloat.instrs_b175 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b176 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 176 (Fn.decfloat.instrs_b176 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b177 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 177 (Fn.decfloat.instrs_b177 place_decfloat) := by
  chat_stack_block_ext [8344, 8344] ends chat_neutral_edge 4

theorem b178 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 178 (Fn.decfloat.instrs_b178 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344] ends chat_neutral_edge 4

theorem b179 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 179 (Fn.decfloat.instrs_b179 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b180 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 180 (Fn.decfloat.instrs_b180 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b180 place_decfloat).map) live |>.elim

theorem b181 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 181 (Fn.decfloat.instrs_b181 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344, 8344] ends chat_neutral_edge 4

theorem b182 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 182 (Fn.decfloat.instrs_b182 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b182 place_decfloat).map) live |>.elim

theorem b183 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 183 (Fn.decfloat.instrs_b183 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b183 place_decfloat).map) live |>.elim

theorem b184 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 184 (Fn.decfloat.instrs_b184 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344] ends chat_cut_edge 4 Fn.decfloat.t_b184 place_decfloat

theorem b185 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 185 (Fn.decfloat.instrs_b185 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b185 place_decfloat).map) live |>.elim

theorem b186 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 186 (Fn.decfloat.instrs_b186 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b186 place_decfloat).map) live |>.elim

theorem b187 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 187 (Fn.decfloat.instrs_b187 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b187 place_decfloat).map) live |>.elim

theorem b188 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 188 (Fn.decfloat.instrs_b188 place_decfloat) := by
  chat_stack_block_ext [8344, 8312, 8312] ends chat_cut_edge 55 Fn.decfloat.t_b188 place_decfloat

theorem b189 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 189 (Fn.decfloat.instrs_b189 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b189 place_decfloat).map) live |>.elim

theorem b190 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 190 (Fn.decfloat.instrs_b190 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b190 place_decfloat).map) live |>.elim

theorem b191 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 191 (Fn.decfloat.instrs_b191 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b191 place_decfloat).map) live |>.elim

theorem b192 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 192 (Fn.decfloat.instrs_b192 place_decfloat) := by
  intro _ notDead
  exact (notDead (deadBlockExt_of_list (blocks := [192]) (by kernel_rfl) (by decide))).elim

theorem b193 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 193 (Fn.decfloat.instrs_b193 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b193 place_decfloat).map) live |>.elim

theorem b194 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 194 (Fn.decfloat.instrs_b194 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b194 place_decfloat).map) live |>.elim

theorem b195 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 195 (Fn.decfloat.instrs_b195 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b195 place_decfloat).map) live |>.elim

theorem b196 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 196 (Fn.decfloat.instrs_b196 place_decfloat) := by
  chat_stack_block_ext [8344, 8344, 8344] ends chat_neutral_edge 4

theorem b197 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 197 (Fn.decfloat.instrs_b197 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b197 place_decfloat).map) live |>.elim

theorem b198 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 198 (Fn.decfloat.instrs_b198 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b198 place_decfloat).map) live |>.elim

theorem b199 : BlockCertificateExt (Fn.decfloat.ir place_decfloat) "decfloat" 199 (Fn.decfloat.instrs_b199 place_decfloat) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.decfloat.instrs_b199 place_decfloat).map) live |>.elim

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.Decfloat.Part4
