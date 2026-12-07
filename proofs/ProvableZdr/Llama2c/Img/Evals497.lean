/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__intscan
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__intscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components cmpR64M64Effect_components
  leaR64Effect_components movM64R64Effect_components movzxR32M8Effect_components
  movR32Imm32Effect_components movzxR32R8Effect_components pushEffect_components movM32Imm32Effect
  storeEffect_components testR8Imm8Effect_components movR64R64Effect_components
  testR64R64Effect_components subMImm8Effect_components xorR32R32Effect_components
  movsxdR64R32Effect_components xorR64R64Effect_components subR64R64Effect_components
  testR32R32Effect_components

theorem_by b105_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b105 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b106_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b106 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b107_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b107 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b108_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b108 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b109_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b109 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b110_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b110 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b111_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b111 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b112_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b112 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b113_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b113 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b114_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b114 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b115_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b115 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__intscan

end ProvableZdr.Llama2c.Img
