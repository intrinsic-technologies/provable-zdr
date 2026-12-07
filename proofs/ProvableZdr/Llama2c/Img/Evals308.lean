/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Mul
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64Imm64Effect_components movR32R32Effect_components
  leaR64Effect_components negR32Effect_components movR64R64Effect_components
  cmovR32R32Effect_components movsxdR64R32Effect_components movM32Imm32Effect storeEffect_components
  movM32R32LowEffect cmpRaxImm32Effect_components leaR32Effect_components
  movR32Imm32Effect_components subR32R32Effect_components subR64Imm8Effect_components
  mulR64Effect_components shrR64Effect_components addR64R64Effect_components
  subR64R64Effect_components addR32Imm8Effect_components movM8R8Effect

theorem_by b414_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b414 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b415_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b415 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b416_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b416 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b417_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b417 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b418_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b418 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b419_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b419 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
