/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Jmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components andR32Imm8Effect_components
  movsxR32R8Effect_components cmpR8Imm8Effect_components cmovR32R32Effect_components
  movM32R32LowEffect storeEffect_components movR32M32LowEffect_components
  andR32Imm32Effect_components testR32Imm32Effect_components leaR32Effect_components
  cmpR32Imm8Effect_components leaR64Effect_components movsxdR64M32Effect_components
  addR64R64Effect_components jmpR64Effect_components cmpMImm8Effect_components
  movR64M64Effect_components movR64R64Effect_components

theorem_by b98_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b98 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b99_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b99 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b100_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b100 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b101_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b101 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b102_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b102 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b103_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b103 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b104_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b104 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b105_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b105 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b106_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b106 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
