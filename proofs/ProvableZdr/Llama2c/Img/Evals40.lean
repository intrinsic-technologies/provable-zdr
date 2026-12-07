/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.matmul
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Paddd
import X86Proofs.Lift.Generated.Values.Pcmpgtb
import X86Proofs.Lift.Generated.Values.Pcmpgtw
import X86Proofs.Lift.Generated.Values.Pmullw
import X86Proofs.Lift.Generated.Values.Pshufd
import X86Proofs.Lift.Generated.Values.Punpcklbw
import X86Proofs.Lift.Generated.Values.Punpcklwd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.matmul

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components addR64R64Effect_components
  movdqaXmmXmmEffect_components movqXmmM64Effect_components movR32R32Effect_components
  andR32Imm8Effect_components pcmpgtbXmmXmmEffect_components addR32R32Effect_components
  punpcklbwXmmXmmEffect_components pmullwXmmXmmEffect_components pshufdXmmXmmImm8Effect_components
  pcmpgtwXmmXmmEffect_components punpcklwdXmmXmmEffect_components padddXmmXmmEffect_components

theorem_by b14_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b14 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b15_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b15 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.matmul

end ProvableZdr.Llama2c.Img
