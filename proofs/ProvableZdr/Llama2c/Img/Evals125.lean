/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.generate
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Divsd
import X86Proofs.Lift.Generated.Values.Imul
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.generate

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components pxorXmmXmmEffect_components
  movR64Imm64Effect_components cvtsi2sdXmmR32Effect_components imulR64Effect_components
  sarR64Effect_components imulR64M64Imm32Effect_components subR64R64Effect_components
  movR32Imm32Effect_components addR64R64Effect_components cvtsi2sdXmmR64Effect_components
  divsdXmmXmmEffect_components mulsdXmmM64Effect_components pushEffect_components
  addR64Imm8Effect_components popR64Effect_components cmpM8Imm8Effect_components

theorem_by b35_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b35 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b36_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b36 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, divsFlags, divsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b37_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b37 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b38_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b38 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b39_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b39 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.generate

end ProvableZdr.Llama2c.Img
