/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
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

attribute [local cfg_eval] movR64M64Effect_components movR64R64Effect_components
  leaR64Effect_components cmpR64R64Effect_components testR8Imm8Effect_components
  movM8Imm8Effect_components subR64Imm8Effect_components xorR32R32Effect_components
  subR64R64Effect_components cmovR64R64Effect_components addR64R64Effect_components
  testM8Imm8Effect_components addMImm8Effect_components cmpMREffect_components

theorem_by b449_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b449 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b450_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b450 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b451_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b451 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b452_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b452 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b453_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b453 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b454_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b454 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b455_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b455 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b456_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b456 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b457_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b457 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b458_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b458 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
