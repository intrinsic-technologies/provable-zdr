/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.Adc
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components imulR32R32Imm32Effect_components
  shrR32Effect_components movsxR32M8Effect_components leaR32Effect_components cdqeEffect_components
  movzxR32M16Effect_components cmpR64R64Effect_components cmovR32R32Effect_components
  movsxdR64R32Effect_components adcR32Imm8Effect_components movM64R64Effect_components
  movM32R32LowEffect storeEffect_components pushEffect_components movR32M32LowEffect_components
  movR64M64Effect_components testR32R32Effect_components movR32R32Effect_components

theorem_by b100_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b100 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b101_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b101 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b102_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b102 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
