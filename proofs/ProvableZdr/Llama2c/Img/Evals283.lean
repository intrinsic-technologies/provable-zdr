/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR64Imm8Effect_components movM32R32Effect_components
  leaR64Effect_components movR32M32LowEffect_components movR32M32Effect_components
  cmpR32Imm8Effect_components movM32R32LowEffect storeEffect_components testR32R32Effect_components
  setccM8Effect addR32Imm8Effect_components imulR64R64Imm32Effect_components shrR64Effect_components
  addR64Imm8Effect_components movM64R64Effect_components shlR64Effect_components
  movR32Imm32Effect_components testR32Imm32Effect_components testR8Imm8Effect_components

theorem_by b201_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b201 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b202_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b202 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b203_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b203 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b204_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b204 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b205_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b205 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b206_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b206 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b207_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b207 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b208_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b208 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b209_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b209 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
