/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR64R64Effect_components testR8R8Effect_components
  movR32R32Effect_components andR32Imm8Effect_components cmpR32Imm8Effect_components
  cmpR64Imm32Effect_components leaR64Effect_components movR64Imm32Effect_components
  movR32Imm32Effect_components subR64R64Effect_components andEaxImm32Effect_components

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

theorem_by b91_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b91 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b92_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b92 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b93_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b93 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b94_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b94 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b95_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b95 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
