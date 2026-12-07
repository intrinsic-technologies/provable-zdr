/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components testM8Imm8Effect_components
  movsxdR64M32Effect_components movM32R32Effect_components movM64R64Effect_components
  pushEffect_components movR32M32Effect_components movR32R32Effect_components
  xorEaxImm32Effect_components testEaxImm32Effect_components cmpM8Imm8Effect_components
  movR32M32LowEffect_components movR32Imm32Effect_components cmpMImm8Effect_components

theorem_by b435_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b435 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b436_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b436 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b437_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b437 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b438_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b438 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b439_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b439 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b440_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b440 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b441_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b441 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b442_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b442 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
