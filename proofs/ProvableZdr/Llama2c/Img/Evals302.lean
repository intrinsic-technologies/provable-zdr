/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpMImm32Effect_components subR64Imm8Effect_components movM32Imm32Effect
  storeEffect_components cmpR64R64Effect_components movR64M64Effect_components
  movR32M32Effect_components subR64R64Effect_components sarR64Effect_components
  leaR32Effect_components movR32Imm32Effect_components addR32Imm8Effect_components
  addR32R32Effect_components cmpR32R32Effect_components leaR64Effect_components
  testR32R32Effect_components cmpMImm8Effect_components

theorem_by b366_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b366 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b367_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b367 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b368_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b368 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b369_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b369 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b370_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b370 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b371_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b371 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b372_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b372 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b373_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b373 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b374_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b374 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b375_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b375 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b376_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b376 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
