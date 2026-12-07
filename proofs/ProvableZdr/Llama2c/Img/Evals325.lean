/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32Effect_components leaR64Effect_components
  movsxdR64M32Effect_components subR64R64Effect_components cmpR64R64Effect_components
  movM32R32Effect_components movR32R32Effect_components movM64R64Effect_components
  movR64R64Effect_components xorR32R32Effect_components movR32M32LowEffect_components
  movM32R32LowEffect storeEffect_components

theorem_by b529_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b529 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b530_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b530 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b531_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b531 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b532_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b532 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b533_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b533 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
