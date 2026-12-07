/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Addsd
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsd
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xorpd

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components cmpR32Imm8Effect_components
  testR32R32Effect_components pxorXmmXmmEffect_components leaR64Effect_components
  cmpMImm8Effect_components movR32R32Effect_components movR64R64Effect_components
  addsdXmmM64Effect_components subR64Imm8Effect_components xorpdXmmM128Effect_components
  movR64M64Effect_components movsdM64XmmEffect_components

theorem_by b87_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b87 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b88_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b88 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b89_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b89 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b90_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b90 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b91_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b91 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b92_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b92 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b93_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b93 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b94_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b94 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b95_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b95 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b96_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b96 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b97_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b97 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
