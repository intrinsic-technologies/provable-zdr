/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Nop
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] orR32Imm8Effect_components cmpAlImm8Effect_components
  movzxR32R8Effect_components movM32Imm32Effect storeEffect_components movM32R32LowEffect
  xorR32R32Effect_components movR64R64Effect_components pushEffect_components nopEffect_components
  movR64M64Effect_components cmpR64M64Effect_components leaR64Effect_components
  movM64R64Effect_components movzxR32M8Effect_components leaR32Effect_components
  cmpR32Imm8Effect_components cmpMImm8Effect_components subR64Imm8Effect_components

theorem_by b115_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b115 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b116_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b116 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b117_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b117 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b118_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b118 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b119_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b119 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b120_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b120 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b121_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b121 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b122_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b122 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b123_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b123 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b124_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b124 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b125_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b125 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
