/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.main
import X86Proofs.Lift.Generated.Values.Andnps
import X86Proofs.Lift.Generated.Values.Andps
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmpss
import X86Proofs.Lift.Generated.Values.Comiss
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.Movaps
import X86Proofs.Lift.Generated.Values.Movq
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Orps
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Unpcklps

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.main

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movssXmmM32Effect_components pxorXmmXmmEffect_components
  movapsXmmXmmEffect_components cmpssXmmXmmImm8Effect_components andpsXmmXmmEffect_components
  andnpsXmmXmmEffect_components orpsXmmXmmEffect_components comissXmmXmmEffect_components
  comissXmmM32Effect_components movM32Imm32Effect storeEffect_components movR64M64Effect_components
  leaR64Effect_components movR64R64Effect_components unpcklpsXmmXmmEffect_components
  movqR64XmmEffect_components pushEffect_components movR32M32LowEffect_components
  testR32R32Effect_components movR32R32Effect_components

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cmpfsFlags, cmpfsSpec, comisExc, comisFlags, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b14_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b14 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [comisExc, comisFlags, mxOr]
  lift_fp_guards
  lift_evaluated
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

theorem_by b17_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b17 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b18_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b18 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.main

end ProvableZdr.Llama2c.Img
