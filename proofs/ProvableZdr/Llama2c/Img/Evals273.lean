/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.printf_core
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.And
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sar
import X86Proofs.Lift.Generated.Values.Shr
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.printf_core

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components movR32Imm32Effect_components
  sarR32Effect_components cdqeEffect_components addR64R64Effect_components
  movM64R64Effect_components leaR64Effect_components movR64M64Effect_components
  movR64R64Effect_components movR32R32Effect_components subR64Imm8Effect_components
  shrR64Effect_components andR32Imm8Effect_components addR32Imm8Effect_components movM8R8Effect
  storeEffect_components testR64R64Effect_components testR8Imm8Effect_components

theorem_by b132_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b132 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b133_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b133 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b134_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b134 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b135_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b135 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b136_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b136 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.printf_core

end ProvableZdr.Llama2c.Img
