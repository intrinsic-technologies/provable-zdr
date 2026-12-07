/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovapsStore
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movsx
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64R32Effect_components movR32R32Effect_components
  leaR64Effect_components addR64Imm8Effect_components imulR64R64Imm8Effect_components
  addR64R64Effect_components movzxR32M8Effect_components leaR32Effect_components
  cmpR32Imm8Effect_components testR32R32Effect_components movR32M32LowEffect_components
  cmpMImm8Effect_components movR64M64Effect_components shlR64Effect_components
  movdqaXmmM128Effect_components movapsM128XmmEffect_components testM8Imm8Effect_components
  movsxR32M8Effect_components movM32R32LowEffect storeEffect_components

theorem_by b90_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b90 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b91_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b91 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
