/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Ucomiss

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pxorXmmXmmEffect_components movR64R64Effect_components
  ucomissXmmXmmEffect_components movM64R64Effect_components movR32R32Effect_components
  movapsXmmXmmEffect_components addR64Imm8Effect_components movssM32XmmEffect_components
  pushEffect_components movR64M64Effect_components movssXmmM32Effect_components
  divssXmmXmmEffect_components addR64R64Effect_components cmpR64R64Effect_components
  testR32R32Effect_components

theorem_by b157_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b157 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b158_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b158 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b159_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b159 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b160_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b160 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b161_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b161 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
