/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components addR64Imm8Effect_components
  pushEffect_components cmpR64Imm8Effect_components movR32Imm32Effect_components
  movR32M32Effect_components testR32R32Effect_components movM32Imm32Effect storeEffect_components
  leaR64Effect_components movR32R32Effect_components popR64Effect_components retEffect_components

theorem_by b558_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b558 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b559_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b559 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b560_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b560 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b561_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b561 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b562_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b562 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b563_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b563 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b564_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b564 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b565_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b565 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b566_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b566 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b567_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b567 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
