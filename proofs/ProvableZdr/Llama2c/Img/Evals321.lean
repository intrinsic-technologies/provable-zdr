/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32Effect_components movR32R32Effect_components
  andR32Imm8Effect_components orR32R32Effect_components subR64R64Effect_components
  xorR32R32Effect_components movR64M64Effect_components movR32Imm32Effect_components
  movM64R64Effect_components movM32R32Effect_components movR64R64Effect_components
  pushEffect_components movR32M32LowEffect_components movM32R32LowEffect storeEffect_components

theorem_by b508_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b508 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b509_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b509 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b510_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b510 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b511_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b511 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
