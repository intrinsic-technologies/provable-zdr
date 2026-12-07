/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components addMImm8Effect_components
  addR64R64Effect_components cmpMREffect_components movM32R32LowEffect storeEffect_components
  leaR64Effect_components cmpR32Imm8Effect_components pxorXmmXmmEffect_components
  xorR32R32Effect_components movR32R32Effect_components movR64R64Effect_components
  addR64M64Effect_components movM64R64Effect_components pushEffect_components

theorem_by b151_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b151 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b152_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b152 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b153_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b153 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b154_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b154 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b155_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b155 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b156_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b156 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
