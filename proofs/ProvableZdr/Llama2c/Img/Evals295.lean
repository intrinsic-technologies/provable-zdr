/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Mul
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR32R32Effect_components
  subR64Imm8Effect_components shlR64ClEffect_components addR64R64Effect_components
  movR64R64Effect_components shrR64Effect_components mulR64Effect_components
  imulR64R64Imm32Effect_components subR64R64Effect_components movM32R32LowEffect
  storeEffect_components cmpR64R64Effect_components testR32R32Effect_components
  movM32R32Effect_components movR32M32Effect_components subMREffect_components
  movR32Imm32Effect_components

theorem_by b301_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b301 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b302_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b302 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b303_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b303 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b304_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b304 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b305_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b305 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b306_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b306 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b307_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b307 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b308_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b308 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b309_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b309 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
