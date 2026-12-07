/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Mul
import X86Proofs.Lift.Generated.Values.Sar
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
  cmpR64Imm8Effect_components testR64R64Effect_components cmpR64R64Effect_components
  sarR32Effect_components movR32M32Effect_components movM8Imm8Effect_components
  testR8R8Effect_components

theorem_by b246_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b246 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b247_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b247 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b248_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b248 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b249_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b249 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b250_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b250 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b251_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b251 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b252_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b252 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b253_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b253 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b254_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b254 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b255_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b255 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b256_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b256 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
