/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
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

attribute [local cfg_eval] cmpR32Imm8Effect_components movR32M32LowEffect_components
  movapsXmmXmmEffect_components xorR32R32Effect_components shufpsXmmXmmImm8Effect_components
  shrR32Effect_components shlR64Effect_components movupsXmmM128Effect_components
  mulpsXmmXmmEffect_components movupsM128XmmEffect_components addR64Imm8Effect_components
  cmpR64R64Effect_components movR32R32Effect_components andR32Imm8Effect_components
  cmpR32R32Effect_components subR32R32Effect_components

theorem_by b198_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b198 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b199_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b199 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b200_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b200 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulpFlags, mulpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b201_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b201 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b202_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b202 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
