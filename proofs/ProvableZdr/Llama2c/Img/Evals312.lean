/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Mul
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR64Effect_components cmpR64R64Effect_components
  movM64R64Effect_components movR64Imm64Effect_components cmovR64R64Effect_components
  movR64M64Effect_components movR64R64Effect_components subR64Imm8Effect_components
  mulR64Effect_components shrR64Effect_components addR64R64Effect_components
  subR64R64Effect_components addR32Imm8Effect_components movM8R8Effect storeEffect_components
  cmpR64Imm8Effect_components testR64R64Effect_components

theorem_by b443_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b443 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b444_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b444 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b445_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b445 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b446_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b446 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b447_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b447 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b448_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b448 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
