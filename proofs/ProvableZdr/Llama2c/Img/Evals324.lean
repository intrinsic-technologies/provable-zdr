/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR64M64Effect_components
  cmpR32R32Effect_components cmovR32R32Effect_components movR32R32Effect_components
  movR32Imm32Effect_components movM32R32Effect_components pushEffect_components
  movR32M32Effect_components leaR64Effect_components movR64R64Effect_components
  subR64R64Effect_components

theorem_by b523_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b523 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b524_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b524 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b525_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b525 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b526_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b526 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b527_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b527 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b528_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b528 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
