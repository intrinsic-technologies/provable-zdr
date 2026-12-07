/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] xorR32R32Effect_components movM64R64Effect_components
  movR64R64Effect_components pushEffect_components movR64M64Effect_components
  movR32R32Effect_components testR32R32Effect_components testR64R64Effect_components
  cmpR64M64Effect_components leaR64Effect_components movzxR32M8Effect_components

theorem_by b196_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b196 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b197_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b197 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b198_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b198 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b199_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b199 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b200_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b200 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b201_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b201 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b202_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b202 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b203_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b203 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b204_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b204 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b205_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b205 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b206_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b206 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b207_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b207 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
