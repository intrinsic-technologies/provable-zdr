/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components leaR32Effect_components
  testR32R32Effect_components cmpR32Imm8Effect_components movsxdR64R32Effect_components
  cmpMImm8Effect_components subR32Imm8Effect_components xorR32R32Effect_components
  andR32Imm32Effect_components addR32Imm8Effect_components cmpR32R32Effect_components
  movM32R32LowEffect storeEffect_components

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

theorem_by b117_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b117 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b118_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b118 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b119_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b119 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b120_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b120 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b121_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b121 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
