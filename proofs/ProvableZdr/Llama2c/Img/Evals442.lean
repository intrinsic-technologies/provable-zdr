/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components cmpR32Imm8Effect_components
  movR32R32Effect_components addR32Imm8Effect_components addR64M64Effect_components
  movM32R32LowEffect storeEffect_components movR64M64Effect_components leaR64Effect_components
  movM64R64Effect_components xorR32R32Effect_components movzxR32M8Effect_components
  movM64Imm32Effect_components movR64R64Effect_components pushEffect_components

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

theorem_by b63_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b63 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
