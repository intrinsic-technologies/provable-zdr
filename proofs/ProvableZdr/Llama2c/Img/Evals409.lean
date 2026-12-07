/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__vdsosym
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Bt
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__vdsosym

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movzxR32M16Effect_components xorR32R32Effect_components
  testAxImm16Effect_components movR32M32LowEffect_components movR64M64Effect_components
  movM64R64Effect_components addR64R64Effect_components pushEffect_components
  movR32Imm32Effect_components testR32R32Effect_components addR64Imm8Effect_components
  cmpR64R64Effect_components movzxR32M8Effect_components movR32R32Effect_components
  andR32Imm8Effect_components btR32R32Effect_components shrR8Effect_components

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

theorem_by b52_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b52 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b53_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b53 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__vdsosym

end ProvableZdr.Llama2c.Img
