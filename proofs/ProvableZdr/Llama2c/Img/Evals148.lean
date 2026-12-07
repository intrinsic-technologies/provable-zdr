/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__libc_exit_fini
import ProvableZdr.Llama2c.Img.Fn.open_
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Not
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Push
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__libc_exit_fini

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] addR64Imm8Effect_components xorR32R32Effect_components
  popR64Effect_components

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__libc_exit_fini

namespace Fn.open_

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pushR64Effect_components movR32R32Effect_components
  subR64Imm8Effect_components andR32Imm8Effect_components movM64R64Effect_components
  xorR32R32Effect_components notR32Effect_components testEaxImm32Effect_components
  leaR64Effect_components movM32Imm32Effect storeEffect_components movR32M32LowEffect_components
  movR64R64Effect_components pushImm8Effect_components orR8Imm8NoRexEffect_components
  movR32Imm32Effect_components movsxdR64R32Effect_components pushEffect_components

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

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.open_

end ProvableZdr.Llama2c.Img
