/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32Effect_components testR32R32Effect_components
  testR8Imm8Effect_components cmpMImm8Effect_components cmpR32Imm32Effect_components
  movR32Imm32Effect_components movR32M32LowEffect_components cmovR32R32Effect_components
  movR32R32Effect_components andR32Imm8Effect_components cmpR32R32Effect_components
  cmpR32Imm8Effect_components leaR32Effect_components subMImm8Effect_components
  subR32R32Effect_components movM32R32LowEffect storeEffect_components

theorem_by b377_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b377 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b378_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b378 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b379_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b379 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b380_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b380 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b381_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b381 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b382_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b382 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b383_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b383 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b384_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b384 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b385_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b385 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b386_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b386 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
