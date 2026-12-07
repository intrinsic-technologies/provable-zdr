/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] andR32Imm8Effect_components leaR64Effect_components
  addR32R32Effect_components movM8R8Effect storeEffect_components andMImm32Effect_components
  movzxR32M8Effect_components orR32Imm8Effect_components xorR32R32Effect_components
  movM32R32Effect_components movR32Imm32Effect_components movM8Imm8RexEffect_components
  movM8Imm8Effect_components addR32Imm8Effect_components addR64R64Effect_components
  cmpR32R32Effect_components leaR32Effect_components movR32R32Effect_components
  movdqaXmmM128Effect_components movupsM128XmmEffect_components movM64R64Effect_components
  movzxR32M16Effect_components pushEffect_components

theorem_by b125_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b125 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b126_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b126 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b127_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b127 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b128_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b128 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b129_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b129 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b130_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b130 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b131_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b131 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
