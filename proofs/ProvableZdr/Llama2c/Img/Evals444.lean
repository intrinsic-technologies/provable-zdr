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
import X86Proofs.Lift.Generated.Values.Setcc
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components testR32R32Effect_components
  movR64M64Effect_components pushEffect_components movM64Imm32Effect_components
  xorR32R32Effect_components cmpMImm8Effect_components setccR8Effect_components movM32R32LowEffect
  storeEffect_components movzxR32M8Effect_components movR64R64Effect_components
  leaR64Effect_components cmpAlImm8Effect_components movM32Imm32Effect

theorem_by b74_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b74 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b75_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b75 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b76_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b76 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b77_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b77 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b78_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b78 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b79_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b79 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b80_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b80 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b81_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b81 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b82_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b82 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b83_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b83 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b84_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b84 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
