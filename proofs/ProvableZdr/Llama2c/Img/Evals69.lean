/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Nop
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64R32Effect_components leaR64Effect_components
  addR64R64Effect_components mulssXmmM32Effect_components addssXmmM32Effect_components
  movssM32XmmEffect_components movR64M64Effect_components addR64Imm8Effect_components
  cmpR64R64Effect_components movR64R64Effect_components movssXmmM32Effect_components
  subR64R64Effect_components cmpR64Imm8Effect_components xorR32R32Effect_components
  nopEffect_components mulssXmmXmmEffect_components

theorem_by b90_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b90 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b91_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b91 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b92_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b92 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b93_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b93 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b94_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b94 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
