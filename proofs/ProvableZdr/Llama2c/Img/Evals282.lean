/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR64M64Effect_components
  movR32R32Effect_components movR32Imm32Effect_components movM32R32Effect_components
  pushEffect_components movR32M32Effect_components shrR32Effect_components andR8M8Effect_components
  movM8R8Effect storeEffect_components addR64Imm8Effect_components andEaxImm32Effect_components
  subR64R64Effect_components movM32Imm32Effect movM64R64Effect_components
  subR64Imm8Effect_components leaR64Effect_components popR64Effect_components

theorem_by b192_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b192 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b193_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b193 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b194_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b194 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b195_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b195 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b196_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b196 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b197_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b197 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b198_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b198 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b199_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b199 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b200_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b200 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
