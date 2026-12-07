/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Div
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movM32Imm32Effect storeEffect_components testR32R32Effect_components
  movR32Imm32Effect_components cmpR64R64Effect_components movR32M32Effect_components
  movR32R32Effect_components xorR32R32Effect_components divR32Effect_components
  leaR32Effect_components addR32Imm8Effect_components addR32R32Effect_components
  movR32M32LowEffect_components orR32Imm8Effect_components cmpR32Imm8Effect_components

theorem_by b399_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b399 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b400_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b400 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b401_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b401 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b402_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b402 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b403_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b403 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b404_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b404 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b405_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b405 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b406_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b406 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
