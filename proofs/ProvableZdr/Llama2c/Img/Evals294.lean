/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR32R32Effect_components movR32R32Effect_components
  setccR8Effect_components xorEaxImm32Effect_components testEaxImm32Effect_components
  testR8R8Effect_components movR32M32LowEffect_components subR32R32Effect_components
  testR32R32Effect_components movM64Imm32Effect_components movM8Imm8Effect_components
  movM32Imm32Effect storeEffect_components

theorem_by b295_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b295 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b296_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b296 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b297_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b297 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b298_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b298 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b299_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b299 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b300_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b300 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
