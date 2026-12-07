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
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components xorR32R32Effect_components
  subR64R64Effect_components cmpR64R64Effect_components movR32M32Effect_components
  cmovR64R64Effect_components leaR64Effect_components movR64M64Effect_components
  movR32M32LowEffect_components movM32R32LowEffect storeEffect_components
  andR32Imm8Effect_components testR32R32Effect_components subR32R32Effect_components
  addMImm8Effect_components movM32R32Effect_components cmpMREffect_components
  testM8Imm8Effect_components

theorem_by b501_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b501 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b502_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b502 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b503_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b503 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b504_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b504 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b505_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b505 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b506_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b506 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b507_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b507 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
