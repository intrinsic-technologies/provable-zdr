/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components cdqeEffect_components andMImm32Effect_components
  orR32M32Effect_components subR64Imm8Effect_components cmpR32R32Effect_components
  testR32R32Effect_components movR64M64Effect_components movR32Imm32Effect_components
  addR32Imm8Effect_components movR32M32LowEffect_components addR32R32Effect_components
  leaR64Effect_components movsxdR64R32Effect_components

theorem_by b53_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b53 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b54_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b54 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b55_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b55 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b56_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b56 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b57_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b57 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b58_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b58 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b59_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b59 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b60_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b60 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
