/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cvtsi2ss
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components pxorXmmXmmEffect_components
  xorR32R32Effect_components leaR64Effect_components addRaxImm32Effect_components
  movM64Imm32Effect_components cvtsi2ssXmmM32Effect_components movM32Imm32Effect
  storeEffect_components movM64R64Effect_components movM32R32Effect_components
  movssM32XmmEffect_components pushEffect_components movR64M64Effect_components
  movssXmmM32Effect_components movR32M32Effect_components divssXmmXmmEffect_components

theorem_by b227_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b227 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b228_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b228 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b229_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b229 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b230_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b230 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b231_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b231 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
