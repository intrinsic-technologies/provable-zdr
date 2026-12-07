/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.alloc_slot

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movdqaXmmM128Effect_components movupsM128XmmEffect_components
  movM64R64Effect_components movzxR32M16Effect_components shrR16Effect_components
  andR32Imm8Effect_components shlR32Effect_components cdqeEffect_components
  movR64R64Effect_components movR64M64Effect_components subR64R64Effect_components
  movsxdR64R32Effect_components imulR64R64Effect_components subR64Imm8Effect_components
  shrR64Effect_components leaR64Effect_components cmpM8Imm8Effect_components
  addR32Imm8Effect_components movzxR32R8Effect_components cmpR64R64Effect_components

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

end Fn.alloc_slot

end ProvableZdr.Llama2c.Img
