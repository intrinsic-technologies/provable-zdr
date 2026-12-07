/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Mul
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components subR64Imm8Effect_components
  mulR64Effect_components shrR64Effect_components leaR64Effect_components addR64R64Effect_components
  subR64R64Effect_components addR32Imm8Effect_components movM8R8Effect storeEffect_components
  cmpR64Imm8Effect_components testR64R64Effect_components testR8Imm8Effect_components
  cmpR64R64Effect_components movM8Imm8Effect_components

theorem_by b470_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b470 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b471_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b471 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b472_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b472 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b473_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b473 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b474_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b474 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b475_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b475 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b476_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b476 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b477_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b477 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b478_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b478 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
