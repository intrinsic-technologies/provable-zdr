/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Xorps

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movssXmmM32Effect_components addR64Imm8Effect_components
  movapsXmmXmmEffect_components xorpsXmmM128Effect_components movssM32XmmEffect_components
  pushEffect_components addssXmmXmmEffect_components divssXmmXmmEffect_components
  mulssXmmXmmEffect_components mulssXmmM32Effect_components cmpR64R64Effect_components
  movR64M64Effect_components movR32R32Effect_components movR32M32Effect_components
  movR64R64Effect_components movM32R32Effect_components

theorem_by b135_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b135 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b136_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b136 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, divsFlags, divsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b137_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b137 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b138_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b138 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
