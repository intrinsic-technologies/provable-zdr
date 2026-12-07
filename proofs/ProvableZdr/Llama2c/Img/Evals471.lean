/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.sift
import ProvableZdr.Llama2c.Img.Fn.trinkle
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Push
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.sift

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR32R32Effect_components
  pushEffect_components addR64Imm32Effect_components popR64Effect_components retEffect_components
  subR32Imm8Effect_components movR64R64Effect_components

theorem_by b11_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b11 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b12_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b12 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.sift

namespace Fn.trinkle

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pushR64Effect_components movR64R64Effect_components
  movR32R32Effect_components movR32Imm32Effect_components subR64Imm32Effect_components
  movR64M64Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.trinkle

end ProvableZdr.Llama2c.Img
