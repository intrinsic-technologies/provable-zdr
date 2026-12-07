/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.trinkle
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Bsf
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.trinkle

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR64R64Effect_components
  pushEffect_components testR32R32Effect_components leaR64Effect_components
  movM64R64Effect_components bsfR64R64Effect_components movR32R32Effect_components
  addR32Imm8Effect_components cmpR32Imm8Effect_components addR32R32Effect_components
  leaR32Effect_components addR64Imm8Effect_components xorR32R32Effect_components movM32R32LowEffect
  storeEffect_components movM64Imm32Effect_components shrR64ClEffect_components
  cmpR64Imm8Effect_components

theorem_by b11_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b11 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b12_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b12 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b14_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b14 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b15_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b15 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b16_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b16 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.trinkle

end ProvableZdr.Llama2c.Img
