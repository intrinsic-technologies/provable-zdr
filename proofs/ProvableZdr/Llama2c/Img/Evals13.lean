/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.malloc_run_state
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.malloc_run_state

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movM64R64Effect_components
  movR64R64Effect_components testR64R64Effect_components setccR8Effect_components
  orR32R32Effect_components

theorem_by b17_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b17 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b18_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b18 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.malloc_run_state

end ProvableZdr.Llama2c.Img
