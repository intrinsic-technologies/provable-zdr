/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Ucomiss
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movssXmmM32Effect_components divssXmmM32Effect_components
  addssXmmXmmEffect_components pxorXmmXmmEffect_components ucomissXmmXmmEffect_components
  movM32R32Effect_components pushEffect_components movR32M32Effect_components
  divssXmmXmmEffect_components xorR32R32Effect_components addssXmmM32Effect_components
  movssM32XmmEffect_components addR64Imm8Effect_components cmpMREffect_components

theorem_by b170_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b170 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, divsFlags, divsSpec, mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b171_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b171 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b172_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b172 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b173_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b173 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, divsFlags, divsSpec, mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b174_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b174 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b175_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b175 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b176_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b176 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b177_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b177 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b178_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b178 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
