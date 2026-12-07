/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movM32R32Effect_components movM32Imm32Effect
  storeEffect_components leaR64Effect_components movM64R64Effect_components
  addR64Imm8Effect_components subR32R32Effect_components movM32R32LowEffect
  movsxR32M8Effect_components subR32Imm8Effect_components cmpR32Imm8Effect_components
  movR32M32LowEffect_components cmpR32Imm32Effect_components imulR32R32Imm8Effect_components
  leaR32Effect_components cmpR32R32Effect_components

theorem_by b70_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b70 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b71_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b71 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b72_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b72 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b73_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b73 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b74_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b74 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b75_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b75 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b76_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b76 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b77_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b77 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b78_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b78 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b79_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b79 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
