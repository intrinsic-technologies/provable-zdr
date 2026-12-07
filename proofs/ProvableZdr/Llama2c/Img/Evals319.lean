/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] addR32Imm8Effect_components subR64Imm8Effect_components movM8R8Effect
  storeEffect_components cmpR64R64Effect_components movR64M64Effect_components
  movR64R64Effect_components leaR64Effect_components testR8Imm8Effect_components
  movM8Imm8Effect_components

theorem_by b492_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b492 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b493_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b493 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b494_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b494 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b495_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b495 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b496_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b496 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b497_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b497 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b498_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b498 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b499_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b499 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b500_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b500 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
