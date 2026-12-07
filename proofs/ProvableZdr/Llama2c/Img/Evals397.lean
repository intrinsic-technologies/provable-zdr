/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__floatscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR64Imm8Effect_components movR32R32Effect_components
  popR64Effect_components cmpR64Imm8Effect_components shlR32Effect_components
  leaR64Effect_components movR32Imm32Effect_components

theorem_by b172_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b172 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b173_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b173 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b174_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b174 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b175_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b175 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b176_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b176 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b177_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b177 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b178_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b178 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b179_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b179 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b180_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b180 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b181_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b181 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b182_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b182 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b183_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b183 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b184_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b184 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b185_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b185 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__floatscan

end ProvableZdr.Llama2c.Img
