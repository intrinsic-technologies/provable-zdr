/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] xorR32Imm32Effect_components andR32Imm32Effect_components
  testR8R8Effect_components movR32M32LowEffect_components movR64M64Effect_components
  movR32R32Effect_components movR32Imm32Effect_components movM32R32Effect_components
  pushEffect_components movR32M32Effect_components movR64R64Effect_components
  cmpMImm8Effect_components testR32R32Effect_components addR64Imm8Effect_components

theorem_by b548_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b548 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b549_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b549 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b550_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b550 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b551_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b551 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b552_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b552 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b553_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b553 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b554_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b554 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b555_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b555 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b556_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b556 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b557_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b557 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
