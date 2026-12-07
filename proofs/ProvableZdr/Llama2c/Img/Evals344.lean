/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__strchrnul
import ProvableZdr.Llama2c.Img.Fn.strcmp
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Nop
import X86Proofs.Lift.Generated.Values.Not
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__strchrnul

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR64R64Effect_components
  leaR64Effect_components notR64Effect_components xorR64R64Effect_components
  andR64R64Effect_components addR64R64Effect_components orR64R64Effect_components
  testR64R64Effect_components addR64Imm8Effect_components movzxR32M8Effect_components
  testR8R8Effect_components cmpR32R32Effect_components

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

theorem_by b12_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b12 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b14_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b14 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__strchrnul

namespace Fn.strcmp

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] xorR32R32Effect_components nopEffect_components
  movzxR32M8Effect_components cmpR8R8Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.strcmp

end ProvableZdr.Llama2c.Img
