/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Mul
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32Effect_components movR64M64Effect_components
  movR32M32LowEffect_components addR32Imm8Effect_components cmpR32Imm8Effect_components
  movR32Imm32Effect_components movM32R32Effect_components pushEffect_components
  movR64R64Effect_components subR64Imm8Effect_components mulR64Effect_components
  shrR64Effect_components leaR64Effect_components addR64R64Effect_components
  subR64R64Effect_components movM8R8Effect storeEffect_components cmpR64Imm8Effect_components
  testR64R64Effect_components

theorem_by b485_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b485 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b486_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b486 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b487_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b487 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b488_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b488 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b489_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b489 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b490_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b490 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b491_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b491 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
