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
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components movR64R64Effect_components
  movR64Imm64Effect_components movR32R32Effect_components movM64R64Effect_components
  movR64M64Effect_components subR64Imm8Effect_components mulR64Effect_components
  shrR64Effect_components addR64R64Effect_components subR64R64Effect_components
  addR32Imm8Effect_components movM8R8Effect storeEffect_components cmpR64Imm8Effect_components
  testR64R64Effect_components leaR32Effect_components movR32M32LowEffect_components
  testR32R32Effect_components

theorem_by b143_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b143 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b144_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b144 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b145_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b145 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b146_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b146 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b147_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b147 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b148_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b148 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b149_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b149 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
