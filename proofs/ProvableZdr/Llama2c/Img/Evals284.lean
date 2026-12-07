/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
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

attribute [local cfg_eval] movM32Imm32Effect storeEffect_components addR64Imm8Effect_components
  movM64R64Effect_components leaR64Effect_components testM8Imm8Effect_components
  movR32M32LowEffect_components leaR32Effect_components cmpR32R32Effect_components
  setccR8Effect_components testR32Imm32Effect_components testR8R8Effect_components
  movR64M64Effect_components xorR32Imm32Effect_components andR32Imm32Effect_components
  movR32R32Effect_components cmovR32R32Effect_components

theorem_by b210_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b210 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b211_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b211 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b212_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b212 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b213_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b213 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b214_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b214 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b215_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b215 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b216_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b216 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b217_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b217 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b218_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b218 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b219_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b219 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
