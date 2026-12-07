/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2f
import ProvableZdr.Llama2c.Img.Fn.__signbitl
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cvtss2sd
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Neg
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Subsd
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor
import X86Proofs.Lift.Generated.Values.Xorpd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2f

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] mulsdXmmXmmEffect_components mulsdXmmM64Effect_components
  subsdXmmXmmEffect_components movapdXmmXmmEffect_components movR32R32Effect_components
  pxorXmmXmmEffect_components leaR64Effect_components movR64R64Effect_components
  shrR32Effect_components xorR32R32Effect_components subR32Imm32Effect_components
  shlR32Effect_components subR32R32Effect_components movR32Imm32Effect_components
  movdXmmR32Effect_components cvtss2sdXmmXmmEffect_components movsdM64XmmEffect_components
  pushEffect_components movsdXmmM64Effect_components testR32R32Effect_components
  xorpdXmmM128Effect_components negR32Effect_components

theorem_by b9_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b9 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b10_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b10 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtss2sdFlags, cvtss2sdSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b11_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b11 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b12_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b12 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2f

namespace Fn.__signbitl

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movzxR32M16Effect_components shrR16Effect_components
  movzxR32R16Effect_components retEffect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__signbitl

end ProvableZdr.Llama2c.Img
