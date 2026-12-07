/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32Imm32Effect_components xorR32R32Effect_components
  movR64R64Effect_components shlR32ClEffect_components sarR32ClEffect_components movM32R32LowEffect
  storeEffect_components subR32Imm8Effect_components cmpM8Imm8Effect_components
  movR32M32LowEffect_components cmpR64R64Effect_components movR64M64Effect_components
  movR32M32Effect_components subR64R64Effect_components sarR64Effect_components
  leaR32Effect_components addR32Imm8Effect_components addR32R32Effect_components
  cmpR32R32Effect_components cmpMImm8Effect_components cmovR32R32Effect_components
  subR32R32Effect_components

theorem_by b324_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b324 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b325_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b325 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b326_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b326 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b327_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b327 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b328_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b328 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b329_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b329 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b330_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b330 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b331_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b331 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
