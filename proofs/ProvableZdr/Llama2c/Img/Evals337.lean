/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.atoi
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.atoi

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxR32M8Effect_components movR32R32Effect_components
  subR32Imm8Effect_components cmpR32Imm8Effect_components cmpR8Imm8Effect_components
  xorR32R32Effect_components movR32Imm32Effect_components addR64Imm8Effect_components
  leaR32Effect_components addR32R32Effect_components subR32R32Effect_components
  negR32Effect_components testR32R32Effect_components cmovR32R32Effect_components
  retEffect_components

theorem_by b2_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b2 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b4_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b4 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b5_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b5 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b6_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b6 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b7_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b7 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b8_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b8 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b9_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b9 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b10_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b10 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b11_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b11 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.atoi

end ProvableZdr.Llama2c.Img
