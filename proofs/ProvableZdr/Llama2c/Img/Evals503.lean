/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Ucomisd
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__rem_pio2_large

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components movR32Imm32Effect_components
  movsxdR64R32Effect_components subR32R32Effect_components movR32M32LowEffect_components
  movR32R32Effect_components sarR32ClEffect_components addR32R32Effect_components
  shlR32ClEffect_components movM32R32LowEffect storeEffect_components testR32R32Effect_components
  pxorXmmXmmEffect_components ucomisdXmmXmmEffect_components xorR32R32Effect_components
  andR32Imm8Effect_components cmpR32R32Effect_components

theorem_by b21_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b21 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b22_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b22 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b23_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b23 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b24_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b24 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b25_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b25 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b26_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b26 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__rem_pio2_large

end ProvableZdr.Llama2c.Img
