/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sqrtss
import X86Proofs.Lift.Generated.Values.Ucomiss
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components movR64M64Effect_components
  movR32R32Effect_components xorR32R32Effect_components divssXmmM32Effect_components
  pxorXmmXmmEffect_components addssXmmM32Effect_components ucomissXmmXmmEffect_components
  sqrtssXmmXmmEffect_components movssXmmM32Effect_components divssXmmXmmEffect_components
  cmpR32Imm8Effect_components addR64R64Effect_components mulssXmmXmmEffect_components
  mulssXmmM32Effect_components movssM32XmmEffect_components addR64Imm8Effect_components
  cmpMREffect_components

theorem_by b162_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b162 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b163_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b163 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b164_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b164 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, divsFlags, divsSpec, mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b165_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b165 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, sqrtsFlags, sqrtsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b166_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b166 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b167_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b167 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b168_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b168 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b169_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b169 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
