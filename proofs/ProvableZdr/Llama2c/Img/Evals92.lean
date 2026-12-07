/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.forward
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Addss
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cvtsi2ss
import X86Proofs.Lift.Generated.Values.Divss
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Mulss
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Sqrtss
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Ucomiss
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.forward

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] divssXmmXmmEffect_components pxorXmmXmmEffect_components
  addssXmmM32Effect_components ucomissXmmXmmEffect_components sqrtssXmmXmmEffect_components
  movssXmmM32Effect_components cmpMImm8Effect_components xorR32R32Effect_components
  mulssXmmXmmEffect_components mulssXmmM32Effect_components movssM32XmmEffect_components
  addR64Imm8Effect_components cmpMREffect_components movR64M64Effect_components
  movR32M32LowEffect_components testR32R32Effect_components cvtsi2ssXmmR32Effect_components
  leaR32Effect_components addRaxImm32Effect_components movM64R64Effect_components

theorem_by b219_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b219 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [addsFlags, addsSpec, divsFlags, divsSpec, mxOr, ucomisExc, ucomisFlags]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b220_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b220 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mxOr, sqrtsFlags, sqrtsSpec]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b221_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b221 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [divsFlags, divsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b222_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b222 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b223_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b223 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [mulsFlags, mulsSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b224_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b224 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b225_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b225 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b226_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b226 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsi2sFlags, cvtsi2sSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.forward

end ProvableZdr.Llama2c.Img
