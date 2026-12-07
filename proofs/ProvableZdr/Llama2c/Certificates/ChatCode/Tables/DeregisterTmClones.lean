import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Img.Fn.deregister_tm_clones.Instrs

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Tables.DeregisterTmClones
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Certificates.ChatCode.Block ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem b0 : BlockCertificateExt (Fn.deregister_tm_clones.ir place_deregister_tm_clones) "deregister_tm_clones" 0 (Fn.deregister_tm_clones.instrs_b0 place_deregister_tm_clones) := by
  chat_stack_block_ext [0, 0, 0, 0] ends chat_neutral_edge 4

private theorem b1 : BlockCertificateExt (Fn.deregister_tm_clones.ir place_deregister_tm_clones) "deregister_tm_clones" 1 (Fn.deregister_tm_clones.instrs_b1 place_deregister_tm_clones) := by
  chat_stack_block_ext [0, 0, 0] ends chat_neutral_edge 4

private theorem b2 : BlockCertificateExt (Fn.deregister_tm_clones.ir place_deregister_tm_clones) "deregister_tm_clones" 2 (Fn.deregister_tm_clones.instrs_b2 place_deregister_tm_clones) := by
  intro live _
  exact (by decide +kernel : ¬ (4,4) ∈ (Fn.deregister_tm_clones.instrs_b2 place_deregister_tm_clones).map) live |>.elim

private theorem b3 : BlockCertificateExt (Fn.deregister_tm_clones.ir place_deregister_tm_clones) "deregister_tm_clones" 3 (Fn.deregister_tm_clones.instrs_b3 place_deregister_tm_clones) := by
  chat_stack_block_ext [0] ends chat_return_edge 4 Fn.deregister_tm_clones.t_b3 place_deregister_tm_clones slots 56

/-- All generated blocks of `deregister_tm_clones`, in the order used by its image certificate. -/
theorem checked : SequenceExt (Fn.deregister_tm_clones.ir place_deregister_tm_clones) "deregister_tm_clones" 0 Fn.deregister_tm_clones.instrs_from0 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil))))

end ProvableZdr.Llama2c.Certificates.ChatCode.Tables.DeregisterTmClones
