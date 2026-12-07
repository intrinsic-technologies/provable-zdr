/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movlps
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Mulps
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Shufps
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movqXmmM64Effect_components movapsXmmXmmEffect_components
  movR64M64Effect_components shufpsXmmXmmImm8Effect_components movqXmmXmmEffect_components
  mulpsXmmXmmEffect_components leaR64Effect_components movlpsM64XmmEffect_components
  testR8Imm8LowEffect_components andR32Imm8Effect_components addR32R32Effect_components
  cdqeEffect_components mulssXmmM32Effect_components movssM32XmmEffect_components
  movR64R64Effect_components movR32R32Effect_components movM32R32Effect_components
  pushEffect_components

theorem_by b127_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b127 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulpFlags, mulpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b128_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b128 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b129_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b129 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b130_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b130 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
