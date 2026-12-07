/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components xorR32R32Effect_components
  movM64Imm32Effect_components movM64R64Effect_components movR64M64Effect_components
  cmpR64M64Effect_components movzxR32M8Effect_components leaR32Effect_components
  cdqeEffect_components cmpM8Imm8Effect_components movM8R8Effect storeEffect_components
  movR64R64Effect_components movR32Imm32Effect_components pushEffect_components
  cmpR64Imm8Effect_components testR64R64Effect_components

theorem_by b178_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b178 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b179_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b179 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b180_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b180 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b181_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b181 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b182_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b182 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b183_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b183 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b184_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b184 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b185_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b185 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
