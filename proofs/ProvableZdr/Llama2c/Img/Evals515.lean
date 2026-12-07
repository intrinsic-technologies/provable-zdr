/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movapd
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Movups
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Unpcklpd
import X86Proofs.Lift.Generated.Values.Xorpd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] pxorXmmXmmEffect_components testR8Imm8Effect_components
  cmpR32Imm8Effect_components addsdXmmM64Effect_components subR64Imm8Effect_components
  movapdXmmM128Effect_components testR32R32Effect_components movR64M64Effect_components
  movupsM128XmmEffect_components movsdM64XmmEffect_components movsdXmmM64Effect_components
  xorpdXmmM128Effect_components unpcklpdXmmXmmEffect_components xorpdXmmXmmEffect_components

theorem_by b115_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b115 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b116_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b116 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b117_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b117 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b118_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b118 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b119_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b119 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b120_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b120 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b121_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b121 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b122_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b122 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
