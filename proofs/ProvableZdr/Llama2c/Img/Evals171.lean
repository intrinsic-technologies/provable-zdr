/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__malloc_alloc_meta

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movM64R64Effect_components movM32Imm32Effect
  storeEffect_components leaR64Effect_components movR32Imm32Effect_components
  movR64R64Effect_components negR64Effect_components andR32Imm32Effect_components
  addR64R64Effect_components addR64Imm32Effect_components cmpR64R64Effect_components
  xorR32R32Effect_components pushEffect_components

theorem_by b33_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b33 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b34_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b34 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b35_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b35 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b36_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b36 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b37_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b37 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b38_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b38 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b39_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b39 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__malloc_alloc_meta

end ProvableZdr.Llama2c.Img
