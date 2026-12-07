/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addps
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components movR32R32Effect_components
  movR64M64Effect_components addR64M64Effect_components pushEffect_components
  testR32R32Effect_components movR32M32Effect_components cmpR32Imm8Effect_components
  leaR64Effect_components subR64R64Effect_components cmpR64Imm8Effect_components
  cmpMImm8Effect_components shrR32Effect_components xorR32R32Effect_components
  shlR64Effect_components movupsXmmM128Effect_components addpsXmmXmmEffect_components
  movupsM128XmmEffect_components addR64Imm8Effect_components cmpR64R64Effect_components

theorem_by b100_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b100 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b101_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b101 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b102_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b102 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b103_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b103 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b104_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b104 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b105_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b105 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b106_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b106 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addpFlags, addpSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
