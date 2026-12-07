/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components xorR32R32Effect_components
  cmpMImm8Effect_components setccR8Effect_components andR32R32Effect_components
  movR64M64Effect_components subR32R32Effect_components movR64R64Effect_components
  subR64R64Effect_components movsxdR64R32Effect_components sarR64Effect_components
  leaR64Effect_components cmpR64R64Effect_components addEaxImm32Effect_components
  movR32R32Effect_components imulR64R64Imm32Effect_components sarR32Effect_components
  leaR32Effect_components movR32Imm32Effect_components addR32Imm8Effect_components

theorem_by b332_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b332 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b333_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b333 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b334_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b334 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
