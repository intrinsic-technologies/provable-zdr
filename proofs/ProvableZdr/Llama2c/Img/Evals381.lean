/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64R32Effect_components movR32M32LowEffect_components
  cmpR32Imm8Effect_components movR32R32Effect_components andEaxImm32Effect_components
  cmpR32R32Effect_components cmpEaxImm32Effect_components leaR32Effect_components
  cmpMImm32Effect_components movR32Imm32Effect_components addR32R32Effect_components
  xorR32R32Effect_components

theorem_by b165_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b165 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b166_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b166 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b167_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b167 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b168_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b168 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b169_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b169 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b170_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b170 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b171_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b171 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b172_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b172 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b173_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b173 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b174_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b174 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b175_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b175 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
