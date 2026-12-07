/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components orR32Imm8Effect_components
  movM32R32LowEffect storeEffect_components cmpR32Imm8Effect_components cmpR32Imm32Effect_components
  movR64M64Effect_components leaR32Effect_components subMImm8Effect_components
  testR32R32Effect_components cmpR64R64Effect_components movR32M32Effect_components
  movR32Imm32Effect_components

theorem_by b387_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b387 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b388_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b388 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b389_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b389 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b390_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b390 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b391_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b391 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b392_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b392 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b393_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b393 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
