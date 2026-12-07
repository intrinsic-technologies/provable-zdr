/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cvtsi2sd
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Mulsd
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] addR32R32Effect_components cdqeEffect_components
  subR64R64Effect_components leaR64Effect_components movR64M64Effect_components
  addR64R64Effect_components movsdXmmM64Effect_components mulsdXmmM64Effect_components
  addR64Imm8Effect_components subR64Imm8Effect_components addsdXmmXmmEffect_components
  cmpR32R32Effect_components movsdM64XmmEffect_components pxorXmmXmmEffect_components
  movR64R64Effect_components xorR32R32Effect_components cvtsi2sdXmmM32Effect_components
  movR32R32Effect_components

theorem_by b61_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b61 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b62_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b62 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b63_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b63 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b64_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b64 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b65_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b65 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b66_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b66 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b67_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b67 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
