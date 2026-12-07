/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64R32Effect_components movR64M64Effect_components
  movzxR32M16Effect_components shlR32Effect_components subR32Imm8Effect_components
  movM32R32LowEffect storeEffect_components testM8Imm8Effect_components cmpMImm32Effect_components
  andRaxImm32Effect_components subR64Imm8Effect_components pxorXmmXmmEffect_components
  movM64Imm32Effect_components movupsM128XmmEffect_components testR64R64Effect_components
  movM64R64Effect_components movR32Imm32Effect_components

theorem_by b103_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b103 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b104_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b104 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b105_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b105 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b106_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b106 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b107_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b107 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b108_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b108 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
