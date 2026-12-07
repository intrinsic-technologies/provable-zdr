/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__toread
import ProvableZdr.Llama2c.Img.Fn.__towrite
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Punpcklqdq
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__toread

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components addR64M64Effect_components
  shrR32Effect_components movqXmmR64Effect_components andR32Imm8Effect_components
  punpcklqdqXmmXmmEffect_components negR32Effect_components movupsM128XmmEffect_components
  popR64Effect_components retEffect_components orR32Imm8Effect_components movM32R32LowEffect
  storeEffect_components movR32Imm32Effect_components

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b4_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b4 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b5_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b5 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__toread

namespace Fn.__towrite

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components leaR32Effect_components
  orR32R32Effect_components movM32R32LowEffect storeEffect_components testAlImm8Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__towrite

end ProvableZdr.Llama2c.Img
