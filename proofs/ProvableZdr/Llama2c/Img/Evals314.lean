/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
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

attribute [local cfg_eval] movR64M64Effect_components leaR64Effect_components
  movR64R64Effect_components movR32M32LowEffect_components cmpR64R64Effect_components
  subR64R64Effect_components movM8Imm8Effect_components movR32Imm32Effect_components
  movM32R32Effect_components movM64R64Effect_components pushEffect_components
  movR32M32Effect_components

theorem_by b459_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b459 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b460_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b460 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b461_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b461 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b462_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b462 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b463_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b463 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b464_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b464 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
