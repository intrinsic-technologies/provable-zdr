/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.encode
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Comiss
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Maxss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Nop

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.encode

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64M64Effect_components movsxdR64R32Effect_components
  movssXmmM32Effect_components comissXmmXmmEffect_components cmovR32M32Effect_components
  maxssXmmXmmEffect_components movM32R32LowEffect storeEffect_components cmovR32R32Effect_components
  movssM32XmmEffect_components movR32M32Effect_components addR64Imm8Effect_components
  leaR32Effect_components cmpR32R32Effect_components cmpR32Imm8Effect_components
  movR32M32LowEffect_components cdqeEffect_components nopEffect_components

theorem_by b12_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b12 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [comisExc, comisFlags, maxsFlags, maxsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b14_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b14 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b15_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b15 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b16_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b16 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.encode

end ProvableZdr.Llama2c.Img
