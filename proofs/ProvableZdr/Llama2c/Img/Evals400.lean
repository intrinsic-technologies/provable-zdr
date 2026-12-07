/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__floatscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components cmpMREffect_components leaR64Effect_components
  movM64R64Effect_components movzxR32M8Effect_components orR32Imm8Effect_components
  cmpR32Imm8Effect_components cmpR64M64Effect_components cmpM8Imm8Effect_components
  setccR8Effect_components movR32Imm32Effect_components testR8R8Effect_components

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

theorem_by b208_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b208 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b209_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b209 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b210_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b210 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b211_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b211 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b212_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b212 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b213_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b213 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b214_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b214 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b215_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b215 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__floatscan

end ProvableZdr.Llama2c.Img
