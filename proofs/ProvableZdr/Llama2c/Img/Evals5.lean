/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.main
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cvtsd2ss
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movss
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Pxor
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.main

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR64R64Effect_components pushEffect_components
  addR64Imm32Effect_components xorR32R32Effect_components popR64Effect_components
  retEffect_components movR64M64Effect_components movM64R64Effect_components
  pxorXmmXmmEffect_components cvtsd2ssXmmXmmEffect_components movssM32XmmEffect_components
  movsxdR64R32Effect_components

theorem_by b28_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b28 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b29_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b29 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b30_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b30 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b31_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b31 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b32_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b32 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b33_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b33 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsd2ssFlags, cvtsd2ssSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

theorem_by b34_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b34 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b35_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b35 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b36_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b36 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b37_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b37 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  cfg_name_stores [cvtsd2ssFlags, cvtsd2ssSpec, mxOr]
  lift_fp_guards
  lift_evaluated
  rfl

end Steps

end Fn.main

end ProvableZdr.Llama2c.Img
