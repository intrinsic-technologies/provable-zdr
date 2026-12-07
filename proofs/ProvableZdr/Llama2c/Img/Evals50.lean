/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Mulps
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Shufps
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Unpckhps

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movupsXmmM128Effect_components addR64Imm8Effect_components
  mulpsXmmXmmEffect_components addssXmmXmmEffect_components movapsXmmXmmEffect_components
  shufpsXmmXmmImm8Effect_components unpckhpsXmmXmmEffect_components cmpR64R64Effect_components
  movR32M32LowEffect_components movR32R32Effect_components andR32Imm8Effect_components
  testAlImm8Effect_components movsxdR64R32Effect_components movssXmmM32Effect_components
  leaR64Effect_components leaR32Effect_components mulssXmmXmmEffect_components
  cmpR32R32Effect_components

theorem_by b8_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b8 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulpFlags, mulpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b9_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b9 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b10_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b10 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
