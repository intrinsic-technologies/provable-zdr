/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__floatscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32Imm32Effect_components cmpMImm8Effect_components
  subMImm8Effect_components movR64M64Effect_components cmpR64Imm8Effect_components
  leaR64Effect_components subR64Imm8Effect_components cmovR64R64Effect_components
  movM64R64Effect_components movR64R64Effect_components pushEffect_components

theorem_by b51_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b51 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b52_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b52 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b53_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b53 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b54_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b54 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b55_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b55 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b56_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b56 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b57_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b57 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b58_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b58 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b59_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b59 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b60_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b60 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b61_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b61 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b62_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b62 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__floatscan

end ProvableZdr.Llama2c.Img
