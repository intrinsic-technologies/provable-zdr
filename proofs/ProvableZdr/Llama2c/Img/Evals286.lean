/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR32R32Effect_components
  movR32Imm32Effect_components movM32R32Effect_components pushEffect_components
  movR32M32Effect_components cmpMImm8Effect_components movR32M32LowEffect_components
  testR32R32Effect_components leaR32Effect_components setccM8Effect storeEffect_components
  imulR64R64Imm32Effect_components shrR64Effect_components leaR64Effect_components
  movM64R64Effect_components subR32Imm8Effect_components movsxdR64R32Effect_components

theorem_by b227_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b227 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b228_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b228 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b229_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b229 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b230_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b230 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b231_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b231 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b232_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b232 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b233_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b233 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b234_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b234 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
