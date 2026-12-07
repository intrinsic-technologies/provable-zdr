/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64M32Effect_components movR64R64Effect_components
  movM32R32Effect_components pushEffect_components movR32M32Effect_components
  leaR64Effect_components subR64R64Effect_components movsxdR64R32Effect_components
  andR32Imm32Effect_components cmpR64R64Effect_components movR32R32Effect_components
  movM64R64Effect_components movR64M64Effect_components testR64R64Effect_components
  cmovR64R64Effect_components movR32Imm32Effect_components

theorem_by b165_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b165 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b166_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b166 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b167_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b167 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b168_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b168 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b169_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b169 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b170_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b170 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
