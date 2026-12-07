import ProvableZdr.Llama2c.Img.Evals8
import ProvableZdr.Llama2c.Basic.Common
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Crt
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Fn.register_tm_clones
set_option maxRecDepth 18000

private theorem beginTable : place_register_tm_clones.pc code 0 + 7 +
    BitVec.signExtend 64 (place_register_tm_clones.rel32 code 0) = 0x417318 := by decide +kernel
private theorem endTable : place_register_tm_clones.pc code 1 + 7 +
    BitVec.signExtend 64 (place_register_tm_clones.rel32 code 1) = 0x417318 := by decide +kernel

attribute [local cfg_eval] leaR64Effect_components subR64R64Effect_components movR64R64Effect_components
  shrR64Effect_components sarR64Effect_components addR64R64Effect_components in
theorem_by registerEval (cm : CodeMap) (m : KernelData) (v : Regs) :
    (b0 place_register_tm_clones).eval (dialect cm) v m = _ := by
  cfg_eval [beginTable,endTable]
  lift_evaluated
  cfg_name_stores
  rfl

end ProvableZdr.Llama2c.Crt
