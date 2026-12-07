/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64M32Effect_components movR64R64Effect_components
  subR64R64Effect_components leaR32Effect_components cmpR64R64Effect_components
  cmovR32R32Effect_components movM32R32LowEffect storeEffect_components movR64M64Effect_components
  testR64R64Effect_components leaR64Effect_components movR32Imm32Effect_components
  movM64R64Effect_components testR32Imm32Effect_components subR64Imm8Effect_components
  movR32R32Effect_components testR8Imm8Effect_components addR64Imm8Effect_components
  negR64Effect_components

theorem_by b137_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b137 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b138_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b138 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b139_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b139 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b140_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b140 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b141_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b141 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b142_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b142 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
