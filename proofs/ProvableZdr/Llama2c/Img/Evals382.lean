/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components andEaxImm32Effect_components
  orMImm8Effect_components testR32R32Effect_components movM32Imm32Effect storeEffect_components
  movR32R32Effect_components movR32Imm32Effect_components xorR32R32Effect_components
  pxorXmmXmmEffect_components cvtsi2sdXmmM32Effect_components cmpEaxImm32Effect_components
  mulsdXmmM64Effect_components movsdM64XmmEffect_components cmpR32R32Effect_components
  addR64Imm8Effect_components movR32M32LowEffect_components

theorem_by b176_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b176 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b177_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b177 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b178_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b178 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b179_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b179 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b180_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b180 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b181_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b181 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b182_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b182 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b183_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b183 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b184_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b184 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b185_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b185 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b186_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b186 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b187_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b187 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b188_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b188 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b189_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b189 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

end ProvableZdr.Llama2c.Img
