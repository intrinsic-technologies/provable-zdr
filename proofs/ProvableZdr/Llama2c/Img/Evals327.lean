/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR32R32Effect_components
  cmpR32R32Effect_components setccR8Effect_components xorEaxImm32Effect_components
  testEaxImm32Effect_components testR8R8Effect_components movR64M64Effect_components
  movR32Imm32Effect_components movM32R32Effect_components movM64R64Effect_components
  pushEffect_components movR32M32Effect_components testM8Imm8Effect_components

theorem_by b540_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b540 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b541_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b541 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b542_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b542 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b543_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b543 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b544_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b544 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b545_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b545 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b546_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b546 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b547_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b547 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
