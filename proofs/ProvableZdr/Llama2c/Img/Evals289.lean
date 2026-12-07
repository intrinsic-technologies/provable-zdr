/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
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

attribute [local cfg_eval] movR64M64Effect_components movR32Imm32Effect_components
  movsxdR64M32Effect_components subR64R64Effect_components movM64R64Effect_components
  movsxdR64R32Effect_components cmpR64R64Effect_components movR64R64Effect_components
  movR32M32LowEffect_components testR32R32Effect_components leaR64Effect_components
  leaR32Effect_components addR32R32Effect_components movM32R32LowEffect storeEffect_components
  movM8Imm8Effect_components addR64Imm8Effect_components

theorem_by b257_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b257 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b258_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b258 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b259_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b259 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b260_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b260 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b261_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b261 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b262_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b262 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b263_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b263 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b264_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b264 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b265_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b265 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
