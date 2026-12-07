/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR64Imm8Effect_components movR32R32Effect_components
  popR64Effect_components andR32Imm32Effect_components leaR32Effect_components cdqeEffect_components
  movM32Imm32Effect storeEffect_components addR32Imm8Effect_components movsxdR64R32Effect_components
  movR32Imm32Effect_components andEaxImm32Effect_components cmpR32R32Effect_components

theorem_by b150_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b150 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b151_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b151 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b152_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b152 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b153_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b153 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b154_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b154 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b155_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b155 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b156_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b156 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b157_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b157 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
