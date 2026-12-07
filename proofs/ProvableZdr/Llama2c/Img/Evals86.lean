/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Mulps
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Shufps
import X86Proofs.Lift.Generated.Values.Unpckhps

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR32M32LowEffect_components
  movR32R32Effect_components cmpR32Imm8Effect_components shrR32Effect_components
  movR64R64Effect_components pxorXmmXmmEffect_components shlR64Effect_components
  addR64R64Effect_components movupsXmmM128Effect_components addR64Imm8Effect_components
  mulpsXmmXmmEffect_components addssXmmXmmEffect_components movapsXmmXmmEffect_components
  shufpsXmmXmmImm8Effect_components unpckhpsXmmXmmEffect_components cmpR64R64Effect_components
  andR32Imm8Effect_components

theorem_by b188_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b188 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b189_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b189 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b190_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b190 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b191_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b191 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulpFlags, mulpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b192_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b192 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
