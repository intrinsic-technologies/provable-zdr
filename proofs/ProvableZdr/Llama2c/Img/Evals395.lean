/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__floatscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] testR32R32Effect_components subR64Imm8Effect_components
  movM64R64Effect_components cmpM8Imm8Effect_components xorR32R32Effect_components
  movR64R64Effect_components pushEffect_components shlR32Effect_components
  movR32R32Effect_components movR32Imm32Effect_components movR64M64Effect_components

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

theorem_by b136_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b136 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b137_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b137 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b138_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b138 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b140_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b140 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b141_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b141 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b142_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b142 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Steps

end Fn.__floatscan

end ProvableZdr.Llama2c.Img
