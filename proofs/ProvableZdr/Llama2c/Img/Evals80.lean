/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addps
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movlps
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movupsXmmM128Effect_components addpsXmmXmmEffect_components
  movupsM128XmmEffect_components addR64Imm8Effect_components cmpR64R64Effect_components
  movR32M32LowEffect_components movR32R32Effect_components andR32Imm8Effect_components
  cmpR32R32Effect_components subR32R32Effect_components cmpR32Imm8Effect_components
  movqXmmM64Effect_components movlpsM64XmmEffect_components testR8Imm8LowEffect_components
  addR32R32Effect_components movsxdR64R32Effect_components leaR64Effect_components
  movssXmmM32Effect_components addssXmmM32Effect_components movssM32XmmEffect_components

theorem_by b145_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b145 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addpFlags, addpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b146_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b146 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b147_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b147 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b148_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b148 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addpFlags, addpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b149_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b149 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b150_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b150 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
