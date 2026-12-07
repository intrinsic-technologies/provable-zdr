/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Mulps
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Shufps
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components movR64R64Effect_components
  subR64R64Effect_components cmpR64Imm8Effect_components cmpMImm8Effect_components
  movR32R32Effect_components movapsXmmXmmEffect_components xorR32R32Effect_components
  shrR32Effect_components shufpsXmmXmmImm8Effect_components shlR64Effect_components
  movupsXmmM128Effect_components mulpsXmmXmmEffect_components movupsM128XmmEffect_components
  addR64Imm8Effect_components cmpR64R64Effect_components andR32Imm8Effect_components
  cmpR32R32Effect_components subR32R32Effect_components cmpR32Imm8Effect_components

theorem_by b121_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b121 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b122_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b122 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b123_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b123 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b124_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b124 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulpFlags, mulpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b125_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b125 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b126_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b126 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
