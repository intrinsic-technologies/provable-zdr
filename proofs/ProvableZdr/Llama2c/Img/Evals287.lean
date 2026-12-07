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
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR32Imm8Effect_components movM32R32LowEffect storeEffect_components
  movR64M64Effect_components testM8Imm8Effect_components movR32M32Effect_components
  leaR64Effect_components cmovR64R64Effect_components addR32Imm8Effect_components
  cmpMImm8Effect_components movM64R64Effect_components movR32M32LowEffect_components
  movR64Imm64Effect_components movR64R64Effect_components movR32R32Effect_components
  negR32Effect_components cmovR32R32Effect_components movsxdR64R32Effect_components
  movsdXmmM64Effect_components movR32Imm32Effect_components movM32R32Effect_components

theorem_by b235_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b235 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b236_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b236 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b237_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b237 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b238_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b238 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b239_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b239 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b240_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b240 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b241_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b241 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b242_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b242 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b244_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b244 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b245_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b245 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
