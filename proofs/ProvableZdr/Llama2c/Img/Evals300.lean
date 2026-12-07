/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Div
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components addR32Imm8Effect_components
  cmpR32Imm8Effect_components movR32M32Effect_components xorR32R32Effect_components
  movR32R32Effect_components divR32Effect_components testR32R32Effect_components
  leaR64Effect_components cmpR64R64Effect_components testAlImm8Effect_components
  cmpR32Imm32Effect_components testM8Imm8Effect_components

theorem_by b335_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b335 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b336_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b336 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b337_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b337 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b338_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b338 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b339_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b339 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b340_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b340 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b341_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b341 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b342_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b342 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b343_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b343 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b344_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b344 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b345_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b345 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b346_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b346 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b347_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b347 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
