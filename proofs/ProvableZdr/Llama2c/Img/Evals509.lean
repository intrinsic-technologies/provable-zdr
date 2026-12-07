/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsxdR64R32Effect_components movsdXmmM64Effect_components
  movR64R64Effect_components movR32R32Effect_components leaR64Effect_components
  subR32Imm8Effect_components movR32M32LowEffect_components subR64Imm8Effect_components
  testR32R32Effect_components movM32R32LowEffect storeEffect_components movM32R32Effect_components
  pushEffect_components movR32M32Effect_components movapdXmmXmmEffect_components

theorem_by b68_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b68 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b69_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b69 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b70_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b70 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b71_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b71 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b72_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b72 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b73_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b73 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
