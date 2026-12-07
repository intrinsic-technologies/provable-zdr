/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Not
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__libc_realloc

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR64Imm32Effect_components cmpR8Imm8Effect_components
  notR32Effect_components testR16Imm16Effect_components movR64R64Effect_components
  movR64M64Effect_components subR64R64Effect_components leaR64Effect_components
  andR64Imm32Effect_components cmpR64R64Effect_components cmpR64Imm8Effect_components

theorem_by b70_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b70 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b71_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b71 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b72_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b72 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b73_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b73 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b74_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b74 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b75_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b75 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__libc_realloc

end ProvableZdr.Llama2c.Img
