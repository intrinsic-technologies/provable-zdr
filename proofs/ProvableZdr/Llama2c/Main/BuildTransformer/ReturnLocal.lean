import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock

namespace ProvableZdr.Llama2c.Composition.ReturnBlock
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Expiry leaves the source block's ALU results, stack reads, and return target unchanged. -/
theorem localBodies : ExpiryLocal Img.code (Img.Fn.read_checkpoint.b22 Img.place_read_checkpoint) ∧
    ExpiryLocal Img.code (Img.Fn.build_transformer.b1 Img.place_build_transformer) := by
  constructor <;> simp only [Img.Fn.read_checkpoint.b22,Img.Fn.build_transformer.b1,ExpiryLocal,and_true]
  all_goals repeat' apply And.intro
  all_goals first
    | (intro args m v k go; exact op_eval_backing _ _ _ _ _ _ go)
    | intros args k f st dl tm
  all_goals first
    | (apply out_eval_expired
       first | exact (popR64Effect_footprint ..).isLocal
             | exact (retEffect_footprint (0#64)).isLocal
             | exact (addR64Imm8Effect_footprint ..).isLocal
             | exact (movR64R64Effect_footprint ..).isLocal
             | exact (leaR64Effect_footprint ..).isLocal)
    | (rw [exec_rip_kernel (by intro t; rfl),exec_rip_kernel (by intro t; rfl)]; rfl)
    | (change some (_,_) = Option.map _ (some (_,_)); rfl)
    | (rw [exec_pop_kernel (by intro t; rfl),exec_pop_kernel (by intro t; rfl)])
    | (rw [exec_ret_kernel (by intro t; rfl),exec_ret_kernel (by intro t; rfl)])
  all_goals simp only [read_opState_expired, readable_expired, memLoad_expiredKernel]
  all_goals split <;> simp_all

end ProvableZdr.Llama2c.Composition.ReturnBlock
