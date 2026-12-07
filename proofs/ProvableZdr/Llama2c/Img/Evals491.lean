/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__intscan
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__intscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] xorR32R32Effect_components movR64R64Effect_components
  pushEffect_components movM32Imm32Effect storeEffect_components addR64Imm8Effect_components
  popR64Effect_components retEffect_components movsxdR64R32Effect_components leaR64Effect_components
  movzxR32M8Effect_components cmpR32R32Effect_components cmpR32Imm8Effect_components
  leaR32Effect_components testR32R32Effect_components imulR32R32Imm8Effect_components
  shrR32Effect_components andR32Imm8Effect_components movsxR32M8Effect_components

theorem_by b43_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b43 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b44_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b44 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b45_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b45 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b46_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b46 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b47_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b47 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b48_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b48 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b49_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b49 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b50_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b50 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b51_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b51 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__intscan

end ProvableZdr.Llama2c.Img
