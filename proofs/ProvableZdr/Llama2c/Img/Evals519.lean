/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.mbrtowc
import ProvableZdr.Llama2c.Img.Fn.mbsinit
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.mbrtowc

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components movzxR32M8Effect_components
  movR32R32Effect_components sarR32Effect_components shrR8Effect_components
  movzxR32R8Effect_components addR32R32Effect_components subR32Imm8Effect_components
  orR32R32Effect_components cmpR32Imm8Effect_components shlR32Effect_components
  addR64Imm8Effect_components subR64Imm8Effect_components addR32Imm8Effect_components
  testR64R64Effect_components movM32Imm32Effect storeEffect_components subR64R64Effect_components
  movM32R32Effect_components

theorem_by b16_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b16 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b17_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b17 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b18_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b18 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b19_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b19 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b20_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b20 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b21_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b21 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b22_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b22 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.mbrtowc

namespace Fn.mbsinit

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32Imm32Effect_components testR64R64Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.mbsinit

end ProvableZdr.Llama2c.Img
