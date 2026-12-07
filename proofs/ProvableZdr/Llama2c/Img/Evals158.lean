/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.nontrivial_free

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movM64Imm32Effect_components
  cdqeEffect_components cmpM8Imm8Effect_components leaR32Effect_components
  movsxdR64R32Effect_components leaR64Effect_components cmpMREffect_components
  cmpR32Imm8Effect_components testR32R32Effect_components testR64R64Effect_components
  cmpR64R64Effect_components

theorem_by b27_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b27 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b28_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b28 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b29_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b29 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b30_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b30 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b31_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b31 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b32_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b32 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Fn.nontrivial_free

end ProvableZdr.Llama2c.Img
