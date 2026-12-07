/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.sn_write
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Push
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components movR64M64Effect_components
  subR64M64Effect_components addR64M64Effect_components

theorem_by b286_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b286 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b287_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b287 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

namespace Fn.sn_write

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pushR64Effect_components movR64R64Effect_components
  movR64M64Effect_components subR64R64Effect_components cmpR64R64Effect_components
  cmovR64R64Effect_components testR64R64Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b2_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b2 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.sn_write

end ProvableZdr.Llama2c.Img
