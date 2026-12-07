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
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR64R64Effect_components
  subR64R64Effect_components movsxdR64R32Effect_components sarR64Effect_components
  subR64Imm8Effect_components leaR64Effect_components movR32Imm32Effect_components
  cmovR64R64Effect_components movsxdR64M32Effect_components cmpR64R64Effect_components
  testR64R64Effect_components cmpR32Imm32Effect_components movM32R32Effect_components
  testR32R32Effect_components movM32Imm32Effect storeEffect_components addR32R32Effect_components
  movR32M32LowEffect_components orR32Imm8Effect_components movM32R32LowEffect
  cmpMImm8Effect_components

theorem_by b407_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b407 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b408_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b408 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b409_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b409 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b410_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b410 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b411_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b411 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b412_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b412 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b413_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b413 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
