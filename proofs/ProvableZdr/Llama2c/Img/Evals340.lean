/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.memchr
import ProvableZdr.Llama2c.Img.Fn.strtod
import ProvableZdr.Llama2c.Img.Fn.strtox
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.strtox

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] testR64R64Effect_components movR64M64Effect_components
  subR64M64Effect_components addR64M64Effect_components addR64R64Effect_components
  movM64R64Effect_components addR64Imm32Effect_components popR64Effect_components
  retEffect_components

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

theorem_by b4_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b4 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.strtox

namespace Fn.strtod

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR64Imm8Effect_components movR32Imm32Effect_components
  pushEffect_components

-- b1: no step equation: x87-store: fstp64Effect

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.strtod

namespace Fn.memchr

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components movzxR32R8Effect_components
  addR64Imm8Effect_components subR64Imm8Effect_components testR8Imm8LowEffect_components
  testR64R64Effect_components movzxR32M8Effect_components cmpR32R32Effect_components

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

theorem_by b4_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b4 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b5_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b5 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.memchr

end ProvableZdr.Llama2c.Img
