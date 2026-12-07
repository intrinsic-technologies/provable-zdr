/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.sample_topp
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Comiss
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Shl
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.sample_topp

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] addssXmmM32Effect_components comissXmmXmmEffect_components
  movR32M32LowEffect_components addR64Imm8Effect_components popR64Effect_components
  retEffect_components mulssXmmXmmEffect_components leaR32Effect_components cdqeEffect_components
  shlR64Effect_components movR32Imm32Effect_components xorR32R32Effect_components
  movR64R64Effect_components pushEffect_components movR64Imm32Effect_components
  pxorXmmXmmEffect_components

theorem_by b13_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b13 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, comisExc, comisFlags, mxOr]
  lift_fp_guards
  lift_evaluated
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
  cfg_name_stores [mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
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

theorem_by b19_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b19 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b20_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b20 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.sample_topp

end ProvableZdr.Llama2c.Img
