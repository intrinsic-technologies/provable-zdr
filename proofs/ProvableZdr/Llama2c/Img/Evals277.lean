/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components cmpR32R32Effect_components
  movR32R32Effect_components cmovR32R32Effect_components cmpMREffect_components
  testR32Imm32Effect_components movR64M64Effect_components testM8Imm8Effect_components
  setccR8Effect_components movM32R32Effect_components pushEffect_components
  movR32M32Effect_components movR64R64Effect_components testR32R32Effect_components

theorem_by b155_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b155 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b156_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b156 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b157_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b157 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b158_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b158 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b159_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b159 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b160_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b160 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b161_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b161 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b162_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b162 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b163_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b163 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b164_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b164 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
