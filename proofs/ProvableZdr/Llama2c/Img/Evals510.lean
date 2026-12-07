/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Comisd
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Cvttpd2dq
import X86Proofs.Lift.Generated.Values.Cvttsd2si
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Subsd
import X86Proofs.Lift.Generated.Values.Unpcklpd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32R32Effect_components movapdXmmXmmEffect_components
  movM64R64Effect_components negR32Effect_components movM32R32LowEffect storeEffect_components
  movM32R32Effect_components pushEffect_components movsdXmmM64Effect_components
  movR32M32LowEffect_components movR32M32Effect_components comisdXmmXmmEffect_components
  movR64M64Effect_components pxorXmmXmmEffect_components addR32Imm8Effect_components
  mulsdXmmXmmEffect_components cvttsd2siR32XmmEffect_components cvtsi2sdXmmR32Effect_components
  subsdXmmXmmEffect_components unpcklpdXmmXmmEffect_components cvttpd2dqXmmXmmEffect_components
  movqM64XmmEffect_components

theorem_by b74_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b74 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b75_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b75 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [comisExc, comisFlags, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b76_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b76 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, cvttpd2dqFlags, cvttpd2dqSpec, cvtts2siFlags, cvtts2siSpec, mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b77_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b77 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtts2siFlags, cvtts2siSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
