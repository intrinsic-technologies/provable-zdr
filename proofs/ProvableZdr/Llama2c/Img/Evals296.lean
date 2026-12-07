/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR32Imm32Effect_components
  leaR64Effect_components cmpR32R32Effect_components cmovR32R32Effect_components
  xorR32R32Effect_components testR8R8Effect_components movM32R32LowEffect storeEffect_components
  movM32R32Effect_components negR32Effect_components addR64Imm8Effect_components
  movR32R32Effect_components andR32R32Effect_components shrR32ClEffect_components
  addR32R32Effect_components imulR32R32Effect_components cmpR64R64Effect_components
  movR32M32Effect_components testR32R32Effect_components

theorem_by b310_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b310 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b311_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b311 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b312_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b312 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b313_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b313 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b314_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b314 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b315_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b315 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b316_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b316 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b317_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b317 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
