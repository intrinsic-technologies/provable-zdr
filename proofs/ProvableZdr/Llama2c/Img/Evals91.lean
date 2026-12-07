/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Ucomiss
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components xorR32R32Effect_components
  movssXmmM32Effect_components pxorXmmXmmEffect_components mulssXmmXmmEffect_components
  addssXmmXmmEffect_components divssXmmXmmEffect_components addssXmmM32Effect_components
  ucomissXmmXmmEffect_components movM32R32Effect_components pushEffect_components
  movR32M32Effect_components

theorem_by b211_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b211 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b212_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b212 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b213_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b213 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b214_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b214 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b215_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b215 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b216_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b216 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, divsFlags, divsSpec, mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b217_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b217 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b218_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b218 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
