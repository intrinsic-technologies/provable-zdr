/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.sample_part_0
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Divps
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movhps
import X86Proofs.Lift.Generated.Values.Movlps
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Shufps
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.sample_part_0

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movqXmmM64Effect_components movapsXmmXmmEffect_components
  shufpsXmmXmmImm8Effect_components movhpsXmmM64Effect_components divpsXmmXmmEffect_components
  movlpsM64XmmEffect_components testR8Imm8LowEffect_components andR32Imm8Effect_components
  addR32R32Effect_components cdqeEffect_components leaR64Effect_components
  movssXmmM32Effect_components divssXmmXmmEffect_components movssM32XmmEffect_components
  movR64M64Effect_components pxorXmmXmmEffect_components movR64R64Effect_components
  shrR64Effect_components xorR64R64Effect_components shlR64Effect_components

theorem_by b23_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b23 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divpFlags, divpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b24_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b24 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b25_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b25 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b26_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b26 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.sample_part_0

end ProvableZdr.Llama2c.Img
