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
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR32R32Effect_components movM32R32Effect_components
  movR32R32Effect_components setccM8Effect storeEffect_components movzxR32M8Effect_components
  testR32Imm32Effect_components testR8R8Effect_components xorR32R32Effect_components
  leaR64Effect_components cmpR64R64Effect_components movR64M64Effect_components
  movR32M32LowEffect_components testR32R32Effect_components addR64Imm8Effect_components
  movR64R64Effect_components movM64R64Effect_components pushEffect_components
  movR32M32Effect_components movsxdR64R32Effect_components addR64R64Effect_components
  testM8Imm8Effect_components

theorem_by b177_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b177 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b178_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b178 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b179_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b179 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b180_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b180 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b181_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b181 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b182_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b182 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b183_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b183 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b184_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b184 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
