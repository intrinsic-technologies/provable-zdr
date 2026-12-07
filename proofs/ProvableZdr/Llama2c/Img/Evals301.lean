/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components sarR32Effect_components
  cmpR32R32Effect_components movR32M32LowEffect_components testR32R32Effect_components
  movR64M64Effect_components cmpM8Imm8Effect_components movM32R32LowEffect storeEffect_components
  leaR64Effect_components cmpR64R64Effect_components cmovR64R64Effect_components
  addR32R32Effect_components addMImm8Effect_components

theorem_by b348_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b348 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b349_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b349 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b350_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b350 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b351_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b351 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b352_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b352 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b353_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b353 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b354_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b354 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b355_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b355 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b356_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b356 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b357_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b357 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b358_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b358 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b359_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b359 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b360_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b360 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b361_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b361 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b362_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b362 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b363_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b363 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b364_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b364 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b365_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b365 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
