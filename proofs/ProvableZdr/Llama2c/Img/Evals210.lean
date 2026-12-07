/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.powf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Cvtss2sd
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Subsd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.powf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components pxorXmmXmmEffect_components
  leaR64Effect_components movsdXmmM64Effect_components movR32R32Effect_components
  andR32Imm32Effect_components cvtss2sdXmmXmmEffect_components shrR32Effect_components
  subR32R32Effect_components sarR32Effect_components andR32Imm8Effect_components
  cvtsi2sdXmmR32Effect_components movdXmmR32Effect_components shlR64Effect_components
  addR64R64Effect_components mulsdXmmM64Effect_components addsdXmmM64Effect_components
  subsdXmmXmmEffect_components mulsdXmmXmmEffect_components movapdXmmXmmEffect_components
  addsdXmmXmmEffect_components

theorem_by b2_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b2 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, cvtss2sdFlags, cvtss2sdSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, cvtss2sdFlags, cvtss2sdSpec, mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.powf

end ProvableZdr.Llama2c.Img
