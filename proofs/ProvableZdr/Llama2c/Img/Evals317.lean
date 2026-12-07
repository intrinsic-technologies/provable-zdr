/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components testM8Imm8Effect_components
  subMImm8Effect_components addR64Imm8Effect_components cmpR64R64Effect_components
  movR32M32LowEffect_components testR32R32Effect_components movR32M32Effect_components
  leaR64Effect_components movR64R64Effect_components xorR32R32Effect_components
  movM32R32Effect_components subR64R64Effect_components movM64R64Effect_components
  cmovR64R64Effect_components movR32Imm32Effect_components addR64R64Effect_components
  cmpR32R32Effect_components cmovR32R32Effect_components movsxdR64R32Effect_components
  pushEffect_components

theorem_by b479_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b479 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b480_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b480 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b481_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b481 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b482_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b482 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b483_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b483 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b484_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b484 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
