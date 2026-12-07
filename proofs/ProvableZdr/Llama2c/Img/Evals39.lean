/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.matmul
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movd
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Paddd
import X86Proofs.Lift.Generated.Values.Pmaddwd
import X86Proofs.Lift.Generated.Values.Psrldq
import X86Proofs.Lift.Generated.Values.Punpckhbw
import X86Proofs.Lift.Generated.Values.Punpcklbw
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.matmul

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] punpckhbwXmmXmmEffect_components movdqaXmmXmmEffect_components
  punpcklbwXmmXmmEffect_components pmaddwdXmmXmmEffect_components padddXmmXmmEffect_components
  cmpR64R64Effect_components movR32R32Effect_components psrldqXmmImm8Effect_components
  andR32Imm8Effect_components movdR32XmmEffect_components cmpR32R32Effect_components
  subR32R32Effect_components leaR32Effect_components cmpR32Imm8Effect_components

theorem_by b11_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b11 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b12_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b12 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.matmul

end ProvableZdr.Llama2c.Img
