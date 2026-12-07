/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.quantize
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Andps
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Maxss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Nop
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.quantize

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components movsxdR64R32Effect_components
  pxorXmmXmmEffect_components imulR32R32Effect_components leaR64Effect_components
  addR64R64Effect_components nopEffect_components movssXmmM32Effect_components
  andpsXmmM128Effect_components addR64Imm8Effect_components maxssXmmXmmEffect_components
  movapsXmmXmmEffect_components cmpR64R64Effect_components movR64M64Effect_components
  divssXmmM32Effect_components xorR32R32Effect_components movssM32XmmEffect_components
  leaR32Effect_components addR32Imm8Effect_components pushEffect_components

theorem_by b4_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b4 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b5_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b5 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [maxsFlags, maxsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b6_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b6 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b7_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b7 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.quantize

end ProvableZdr.Llama2c.Img
