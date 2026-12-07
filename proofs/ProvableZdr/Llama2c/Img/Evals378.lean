/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components andEaxImm32Effect_components
  cmpR32R32Effect_components movR32M32LowEffect_components cmpEaxImm32Effect_components
  testR32R32Effect_components pxorXmmXmmEffect_components cvtsi2sdXmmM32Effect_components
  mulsdXmmM64Effect_components movsdM64XmmEffect_components movR32Imm32Effect_components
  subR32R32Effect_components cmpR32Imm8Effect_components

theorem_by b135_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b135 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b136_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b136 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b137_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b137 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b138_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b138 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b139_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b139 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b140_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b140 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b141_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b141 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b142_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b142 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b143_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b143 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b144_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b144 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b145_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b145 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b146_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b146 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b147_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b147 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b148_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b148 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b149_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b149 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
