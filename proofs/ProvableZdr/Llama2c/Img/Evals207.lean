/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__malloc_allzerop
import ProvableZdr.Llama2c.Img.Fn.expf
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cvtss2sd
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__malloc_allzerop

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components andR32Imm8Effect_components
  leaR64Effect_components movzxR32M16Effect_components andR64Imm32Effect_components
  shlR32Effect_components subR64Imm8Effect_components cdqeEffect_components
  cmpR64R64Effect_components setccR8Effect_components movzxR32R8Effect_components
  cmpMImm32Effect_components movR32Imm32Effect_components movR32R32Effect_components
  retEffect_components

theorem_by b30_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b30 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b31_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b31 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b32_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b32 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b33_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b33 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__malloc_allzerop

namespace Fn.expf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movdR32XmmEffect_components pxorXmmXmmEffect_components
  movR32R32Effect_components cvtss2sdXmmXmmEffect_components shrR32Effect_components
  andEaxImm32Effect_components cmpEaxImm32Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtss2sdFlags, cvtss2sdSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.expf

end ProvableZdr.Llama2c.Img
