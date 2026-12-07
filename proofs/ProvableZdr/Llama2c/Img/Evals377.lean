/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components movsxdR64R32Effect_components
  movR32R32Effect_components andR32Imm32Effect_components movR32M32LowEffect_components
  orR32M32Effect_components movM32R32LowEffect storeEffect_components cmpR32R32Effect_components
  movM64R64Effect_components movR32M32Effect_components movM32Imm32Effect
  cmpR32Imm8Effect_components movR32Imm32Effect_components subR32R32Effect_components
  movsdXmmM64Effect_components

theorem_by b122_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b122 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b123_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b123 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b124_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b124 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b125_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b125 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b126_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b126 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b127_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b127 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b128_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b128 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b129_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b129 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b130_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b130 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b131_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b131 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b132_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b132 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b134_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b134 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
