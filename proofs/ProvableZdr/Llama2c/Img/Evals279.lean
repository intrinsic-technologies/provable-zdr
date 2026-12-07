/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32Effect_components leaR64Effect_components
  movR64R64Effect_components cmpM8Imm8Effect_components movR64M64Effect_components
  testR64R64Effect_components movM8R8Effect storeEffect_components movR32R32Effect_components
  movR32Imm32Effect_components andR32Imm32Effect_components movM32Imm32Effect
  movM64R64Effect_components movM32R32LowEffect movR64Imm32Effect_components
  cmpR64Imm32Effect_components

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

theorem_by b176_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b176 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
