/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc
import X86Proofs.Lift.Generated.Values.Adc
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Not
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__libc_realloc

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] orR32R32Effect_components leaR32Effect_components notR32Effect_components
  andR32R32Effect_components leaR64Effect_components imulR32R32Imm32Effect_components
  shrR32Effect_components movsxR32M8Effect_components movsxdR64R32Effect_components
  movzxR32M16Effect_components cmpR64R64Effect_components addR32Imm8Effect_components
  adcR32Imm8Effect_components movzxR32R8Effect_components cmpR32R32Effect_components
  movR64R64Effect_components pushEffect_components testR64R64Effect_components

theorem_by b41_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b41 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b42_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b42 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b43_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b43 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b44_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b44 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b45_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b45 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b46_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b46 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__libc_realloc

end ProvableZdr.Llama2c.Img
