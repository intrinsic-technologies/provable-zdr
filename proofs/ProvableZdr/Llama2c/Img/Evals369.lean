/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR32R32Effect_components
  shrR32Effect_components addR32R32Effect_components sarR32Effect_components negR32Effect_components
  cdqeEffect_components cmpR64R64Effect_components addR32Imm8Effect_components
  testR32R32Effect_components cmpR32Imm8Effect_components movsxdR64R32Effect_components
  leaR32Effect_components

theorem_by b45_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b45 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b46_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b46 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b47_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b47 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b48_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b48 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b49_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b49 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b50_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b50 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b51_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b51 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b52_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b52 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b53_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b53 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b54_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b54 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
