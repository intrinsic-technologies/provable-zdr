/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Pop

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR32R32Effect_components
  movR64R64Effect_components movR32M32Effect_components pushEffect_components
  addR64Imm32Effect_components popR64Effect_components retEffect_components addMREffect_components
  addMImm8Effect_components cmpMREffect_components movM32R32LowEffect storeEffect_components
  leaR64Effect_components movM64R64Effect_components

theorem_by b207_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b207 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b208_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b208 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b209_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b209 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b210_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b210 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
