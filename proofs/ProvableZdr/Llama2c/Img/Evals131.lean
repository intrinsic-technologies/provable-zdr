/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.chat
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovapsStore
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.chat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movR32Imm32Effect_components
  pushEffect_components testR64R64Effect_components movR64R64Effect_components
  movdqaXmmM128Effect_components movM16R16Effect storeEffect_components xorR32R32Effect_components
  movapsM128XmmEffect_components leaR64Effect_components

theorem_by b26_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b26 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b27_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b27 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b28_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b28 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b29_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b29 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b30_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b30 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b31_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b31 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b32_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b32 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.chat

end ProvableZdr.Llama2c.Img
