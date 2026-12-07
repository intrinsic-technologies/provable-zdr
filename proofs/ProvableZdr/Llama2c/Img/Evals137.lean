/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.chat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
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

namespace Fn.chat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movM8Imm8Effect_components cmpM8Imm8Effect_components
  movR64M64Effect_components movR64R64Effect_components xorR32R32Effect_components
  movR32Imm32Effect_components movM64R64Effect_components pushEffect_components
  cmpR32Imm8Effect_components movzxR32M8Effect_components addR32R32Effect_components
  cdqeEffect_components leaR64Effect_components testR64R64Effect_components

theorem_by b82_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b82 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b83_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b83 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b84_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b84 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b85_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b85 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b86_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b86 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b87_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b87 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b88_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b88 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b89_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b89 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b90_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b90 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.chat

end ProvableZdr.Llama2c.Img
