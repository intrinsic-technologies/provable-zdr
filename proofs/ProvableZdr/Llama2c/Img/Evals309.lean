/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR64Imm8Effect_components testR64R64Effect_components
  addR32Imm8Effect_components subR64Imm8Effect_components movM8R8Effect storeEffect_components
  movM8Imm8RexEffect_components movR64R64Effect_components subR64R64Effect_components
  movR32R32Effect_components movzxR32M8Effect_components sarR32Effect_components
  andR32Imm8Effect_components leaR64Effect_components movM64R64Effect_components
  movsxdR64M32Effect_components cmpR64R64Effect_components addR32R32Effect_components

theorem_by b420_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b420 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b421_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b421 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b422_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b422 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b423_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b423 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b424_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b424 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b425_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b425 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b426_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b426 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
