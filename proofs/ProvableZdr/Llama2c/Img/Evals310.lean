/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR32Imm32Effect_components
  subR32R32Effect_components cmpR32R32Effect_components leaR32Effect_components movM32R32LowEffect
  storeEffect_components setccM8Effect testR32Imm32Effect_components movR64M64Effect_components
  testM8Imm8Effect_components movR32R32Effect_components movM32R32Effect_components
  movM64R64Effect_components movR64R64Effect_components pushEffect_components
  movR32M32Effect_components

theorem_by b427_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b427 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b428_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b428 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b429_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b429 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b430_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b430 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b431_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b431 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b432_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b432 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b433_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b433 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b434_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b434 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
