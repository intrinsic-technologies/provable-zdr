/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__floatscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] xorR32R32Effect_components cmpR32Imm8Effect_components
  movR64M64Effect_components cmpR64M64Effect_components leaR64Effect_components
  movM64R64Effect_components movzxR32M8Effect_components movR64R64Effect_components
  movM32R32LowEffect storeEffect_components pushEffect_components movR32M32LowEffect_components
  subR64Imm8Effect_components movR32Imm32Effect_components

theorem_by b92_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b92 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b93_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b93 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b94_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b94 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b95_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b95 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b96_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b96 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b97_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b97 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b98_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b98 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b99_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b99 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b100_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b100 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b101_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b101 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b102_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b102 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b103_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b103 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__floatscan

end ProvableZdr.Llama2c.Img
