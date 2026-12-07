/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__sindf
import ProvableZdr.Llama2c.Img.Fn.copysignl
import ProvableZdr.Llama2c.Img.Fn.frexpl
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cvtsd2ss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Subsd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__sindf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movapdXmmXmmEffect_components movsdXmmM64Effect_components
  mulsdXmmXmmEffect_components mulsdXmmM64Effect_components subsdXmmM64Effect_components
  addsdXmmXmmEffect_components pxorXmmXmmEffect_components cvtsd2ssXmmXmmEffect_components
  retEffect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, cvtsd2ssFlags, cvtsd2ssSpec, mulsFlags, mulsSpec, mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.__sindf

namespace Fn.copysignl

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR64M64Effect_components
  movM32R32LowEffect storeEffect_components movM64R64Effect_components movR64R64Effect_components
  movzxR32M16Effect_components andAxImm16Effect_components andR16Imm16Effect_components
  orR32R32Effect_components movM16R16Effect

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.copysignl

namespace Fn.frexpl

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] subR64Imm8Effect_components

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b1_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b1 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.frexpl

end ProvableZdr.Llama2c.Img
