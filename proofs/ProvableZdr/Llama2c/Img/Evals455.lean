/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movM32R32Effect_components
  addR64Imm8Effect_components movR64M64Effect_components cmpR64R64Effect_components
  movR32M32Effect_components testR32R32Effect_components leaR64Effect_components
  movM64R64Effect_components pushEffect_components testR64R64Effect_components
  xorR32R32Effect_components

theorem_by b186_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b186 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b187_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b187 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b188_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b188 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b189_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b189 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b190_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b190 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b191_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b191 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b192_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b192 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b193_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b193 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b194_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b194 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b195_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b195 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
