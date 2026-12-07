/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpMImm8Effect_components movM8Imm8Effect_components
  leaR32Effect_components movM64R64Effect_components movR32M32Effect_components
  testR32R32Effect_components xorR32R32Effect_components movM32Imm32Effect storeEffect_components
  movM64Imm32Effect_components cmpM8Imm8Effect_components addR64Imm8Effect_components
  movR32Imm32Effect_components leaR64Effect_components movM32R32LowEffect pushEffect_components
  movzxR32M8Effect_components movR32M32LowEffect_components cmpR8Imm8Effect_components

theorem_by b147_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b147 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b148_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b148 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b149_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b149 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
