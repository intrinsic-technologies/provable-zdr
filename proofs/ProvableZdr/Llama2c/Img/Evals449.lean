/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR64M64Effect_components addR64M64Effect_components
  addR64R64Effect_components cmpMImm8Effect_components movR64R64Effect_components
  movR64M64Effect_components movM32R32Effect_components movM32Imm32Effect storeEffect_components
  testR32R32Effect_components movR32Imm32Effect_components cmovR32R32Effect_components
  movM64R64Effect_components

theorem_by b126_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b126 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b127_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b127 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b128_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b128 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b129_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b129 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b130_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b130 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b131_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b131 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b132_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b132 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b133_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b133 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b134_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b134 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b135_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b135 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
