/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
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

attribute [local cfg_eval] movR64M64Effect_components leaR64Effect_components
  movM64R64Effect_components pushEffect_components xorR32R32Effect_components
  movR32M32LowEffect_components andR32Imm8Effect_components movR64R64Effect_components
  movsxdR64M32Effect_components cmpR64R64Effect_components movR32M32Effect_components
  testR32R32Effect_components

theorem_by b107_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b107 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b108_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b108 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b109_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b109 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b110_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b110 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b111_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b111 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b112_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b112 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b113_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b113 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b114_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b114 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b115_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b115 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b116_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b116 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
