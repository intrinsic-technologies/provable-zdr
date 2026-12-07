/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movsxdR64R32Effect_components
  movM64R64Effect_components movR32M32LowEffect_components movR32Imm32Effect_components
  movM32Imm32Effect storeEffect_components cmpR32R32Effect_components cmovR32R32Effect_components
  orR32Imm8Effect_components movM32R32LowEffect movR64R64Effect_components
  subR64Imm8Effect_components shrR64Effect_components andR32Imm8Effect_components
  movzxR32M8Effect_components orR32R32Effect_components movM8R8Effect testR64R64Effect_components
  leaR64Effect_components movR32R32Effect_components testR8Imm8Effect_components

theorem_by b126_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b126 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b127_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b127 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b128_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b128 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b129_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b129 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b130_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b130 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b131_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b131 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
