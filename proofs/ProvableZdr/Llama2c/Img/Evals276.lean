/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] testM8Imm8Effect_components movR32M32Effect_components
  movR32R32Effect_components movR32M32LowEffect_components andEaxImm32Effect_components
  testR32R32Effect_components cmovR32R32Effect_components cmpMImm8Effect_components
  setccR8Effect_components testR8R8Effect_components movsxdR64M32Effect_components
  subR64R64Effect_components movzxR32R8Effect_components addR64R64Effect_components
  cmpR64R64Effect_components cmovR64R64Effect_components movsxdR64R32Effect_components
  movR32Imm32Effect_components subR32R32Effect_components movM32R32LowEffect storeEffect_components
  cmpR32R32Effect_components addR32R32Effect_components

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

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
