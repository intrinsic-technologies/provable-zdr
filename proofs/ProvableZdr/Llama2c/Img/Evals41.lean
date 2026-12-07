/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.matmul
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Movd
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Paddd
import X86Proofs.Lift.Generated.Values.Pcmpgtw
import X86Proofs.Lift.Generated.Values.Pshufd
import X86Proofs.Lift.Generated.Values.Psrlq
import X86Proofs.Lift.Generated.Values.Punpcklwd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.matmul

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pshufdXmmXmmImm8Effect_components padddXmmXmmEffect_components
  movdqaXmmXmmEffect_components pcmpgtwXmmXmmEffect_components punpcklwdXmmXmmEffect_components
  psrlqXmmImm8Effect_components movdR32XmmEffect_components leaR32Effect_components
  movsxdR64R32Effect_components movsxR32M8Effect_components imulR32R32Effect_components
  addR32R32Effect_components cmpR32R32Effect_components

theorem_by b16_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b16 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b17_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b17 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.matmul

end ProvableZdr.Llama2c.Img
