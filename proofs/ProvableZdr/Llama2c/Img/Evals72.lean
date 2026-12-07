/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addps
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movlps
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components andR32Imm8Effect_components
  cmpR32R32Effect_components subR32R32Effect_components cmpR32Imm8Effect_components
  movqXmmM64Effect_components addpsXmmXmmEffect_components movlpsM64XmmEffect_components
  testR8Imm8LowEffect_components addR32R32Effect_components cdqeEffect_components
  leaR64Effect_components movssXmmM32Effect_components addssXmmM32Effect_components
  movssM32XmmEffect_components movR64M64Effect_components cmpMImm8Effect_components

theorem_by b107_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b107 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b108_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b108 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b109_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b109 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addpFlags, addpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b110_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b110 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b111_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b111 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b112_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b112 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
