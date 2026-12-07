/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] testR32R32Effect_components movM32R32Effect_components
  addR64Imm8Effect_components movR64M64Effect_components cmpMImm8Effect_components
  movR64R64Effect_components movM8Imm8Effect_components cmovR64R64Effect_components
  subR64R64Effect_components addR64R64Effect_components sarR64Effect_components
  cmpR64R64Effect_components movR32M32LowEffect_components cmpR32Imm8Effect_components
  addR32Imm8Effect_components movR32Imm32Effect_components movM32R32LowEffect storeEffect_components

theorem_by b318_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b318 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b319_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b319 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b320_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b320 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b321_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b321 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b322_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b322 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b323_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b323 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
