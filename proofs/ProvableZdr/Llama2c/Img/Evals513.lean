/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Subsd
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor
import X86Proofs.Lift.Generated.Values.Xorpd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] addR64Imm32Effect_components movR32R32Effect_components
  popR64Effect_components andR32Imm8Effect_components retEffect_components
  addsdXmmM64Effect_components subR64Imm8Effect_components testR32R32Effect_components
  movapdXmmXmmEffect_components xorpdXmmM128Effect_components movR64M64Effect_components
  leaR64Effect_components movsdM64XmmEffect_components xorR32R32Effect_components
  movsdXmmM64Effect_components subsdXmmXmmEffect_components pxorXmmXmmEffect_components
  addR64Imm8Effect_components cmpR32R32Effect_components

theorem_by b98_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b98 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b99_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b99 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b100_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b100 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b101_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b101 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b102_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b102 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b103_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b103 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, subsFlags, subsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b104_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b104 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b105_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b105 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b106_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b106 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
