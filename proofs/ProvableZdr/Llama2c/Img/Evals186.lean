/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Not
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pxorXmmXmmEffect_components movM64Imm32Effect_components
  movupsM128XmmEffect_components movR64M64Effect_components testR64R64Effect_components
  movdqaXmmM128Effect_components movM64R64Effect_components movR64R64Effect_components
  leaR64Effect_components shrR64Effect_components cmpR64Imm32Effect_components
  movR32R32Effect_components shrR32Effect_components orR32R32Effect_components
  leaR32Effect_components notR32Effect_components andR32R32Effect_components

theorem_by b96_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b96 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b97_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b97 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b98_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b98 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b99_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b99 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
