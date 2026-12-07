/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.sample_part_0
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Divps
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movhps
import X86Proofs.Lift.Generated.Values.Movlps
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Nop
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Shufps
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.sample_part_0

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components movssXmmM32Effect_components
  movR64R64Effect_components shrR32Effect_components shlR64Effect_components
  shufpsXmmXmmImm8Effect_components addR64R64Effect_components nopEffect_components
  movupsXmmM128Effect_components addR64Imm8Effect_components divpsXmmXmmEffect_components
  movupsM128XmmEffect_components cmpR64R64Effect_components andR32Imm8Effect_components
  cmpR32R32Effect_components subR32R32Effect_components cmpR32Imm8Effect_components
  movqXmmM64Effect_components movhpsXmmM64Effect_components movlpsM64XmmEffect_components
  testR8Imm8LowEffect_components

theorem_by b5_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b5 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b6_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b6 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divpFlags, divpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b7_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b7 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b8_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b8 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b9_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b9 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divpFlags, divpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.sample_part_0

end ProvableZdr.Llama2c.Img
