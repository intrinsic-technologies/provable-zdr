/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__init_tls
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.MovapsStore
import X86Proofs.Lift.Generated.Values.Movdqa
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Punpcklqdq
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__init_tls

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movM64R64Effect_components movqXmmR64Effect_components
  movR64R64Effect_components punpcklqdqXmmXmmEffect_components movapsM128XmmEffect_components
  pushEffect_components testR32R32Effect_components movM8Imm8Effect_components movM32Imm32Effect
  storeEffect_components movR32Imm32Effect_components leaR64Effect_components movM32R32LowEffect
  movdqaXmmM128Effect_components movR64M64Effect_components movupsM128XmmEffect_components
  addR64Imm8Effect_components popR64Effect_components retEffect_components

theorem_by b22_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b22 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b23_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b23 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b24_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b24 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b25_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b25 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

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

end Steps

end Fn.__init_tls

end ProvableZdr.Llama2c.Img
