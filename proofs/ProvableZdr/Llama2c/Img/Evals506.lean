/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Subsd
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsdXmmM64Effect_components subsdXmmXmmEffect_components
  movapdXmmXmmEffect_components testR32R32Effect_components movR32R32Effect_components
  movM64R64Effect_components movM32R32LowEffect storeEffect_components movM32R32Effect_components
  movsdM64XmmEffect_components pushEffect_components movR64M64Effect_components
  movR32M32LowEffect_components movR32M32Effect_components addR32Imm8Effect_components
  addR64Imm8Effect_components cmpR32R32Effect_components movR64R64Effect_components
  leaR32Effect_components cdqeEffect_components andMImm32Effect_components

theorem_by b47_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b47 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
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
  cfg_name_stores [mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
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

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
