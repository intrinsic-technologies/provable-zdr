/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64R32Effect_components movR32M32LowEffect_components
  movR32R32Effect_components andR32R32Effect_components imulR32R32Effect_components
  shrR32ClEffect_components addR32R32Effect_components movM32R32LowEffect storeEffect_components
  cmpR32R32Effect_components testR32R32Effect_components andR32Imm32Effect_components
  subR32Imm8Effect_components leaR32Effect_components andEaxImm32Effect_components
  movM32R32Effect_components

theorem_by b158_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b158 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b159_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b159 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b160_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b160 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b161_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b161 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b162_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b162 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b163_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b163 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b164_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b164 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
