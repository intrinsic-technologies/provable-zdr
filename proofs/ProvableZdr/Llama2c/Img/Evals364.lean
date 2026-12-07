/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import ProvableZdr.Llama2c.Img.Fn.scanexp
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Push
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.scanexp

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components negR64Effect_components
  testR32R32Effect_components cmovR64R64Effect_components popR64Effect_components
  retEffect_components

theorem_by b44_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b44 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b45_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b45 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.scanexp

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pushR64Effect_components movR32R32Effect_components
  xorR32R32Effect_components movR64R64Effect_components subR64Imm32Effect_components
  movM32R32LowEffect storeEffect_components movM32R32Effect_components pushEffect_components
  movR32Imm32Effect_components cmpR32Imm8Effect_components

-- b74: no step equation: x87-load: fld64Effect
-- b133: no step equation: x87-load: fld64Effect

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b2_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b2 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
