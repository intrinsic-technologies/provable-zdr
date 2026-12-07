/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] shrR64Effect_components orR64R64Effect_components
  movR64R64Effect_components andR32R32Effect_components movsxdR64R32Effect_components
  cmpR64R64Effect_components subR32R32Effect_components subR32Imm8Effect_components
  movzxR32M8Effect_components testR32R32Effect_components movM16R16Effect storeEffect_components
  shlR32Effect_components cdqeEffect_components movM8Imm8Effect_components
  addR64R64Effect_components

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

end Steps

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
