/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2f
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Comisd
import X86Proofs.Lift.Generated.Values.Cvtss2sd
import X86Proofs.Lift.Generated.Values.Cvttsd2si
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Subsd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2f

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movsdM64XmmEffect_components addR64Imm8Effect_components
  popR64Effect_components retEffect_components movsdXmmM64Effect_components
  pxorXmmXmmEffect_components cvtss2sdXmmXmmEffect_components mulsdXmmXmmEffect_components
  addsdXmmXmmEffect_components subsdXmmXmmEffect_components movapdXmmXmmEffect_components
  cvttsd2siR32XmmEffect_components comisdXmmXmmEffect_components comisdXmmM64Effect_components
  addsdXmmM64Effect_components addR32Imm8Effect_components subsdXmmM64Effect_components
  subR32Imm8Effect_components

theorem_by b3_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b3 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b4_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b4 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, cvtss2sdFlags, cvtss2sdSpec, mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b5_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b5 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [comisExc, comisFlags, cvtts2siFlags, cvtts2siSpec, mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b6_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b6 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [comisExc, comisFlags, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b7_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b7 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b8_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b8 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.__rem_pio2f

end ProvableZdr.Llama2c.Img
