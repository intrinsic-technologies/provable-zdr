/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movM64Imm32Effect_components xorR32R32Effect_components
  cmpMREffect_components movR32M32LowEffect_components testR32R32Effect_components
  cmpMImm8Effect_components movR64M64Effect_components movM64R64Effect_components
  subR64M64Effect_components addR64M64Effect_components addR64R64Effect_components

theorem_by b238_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b238 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b239_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b239 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b240_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b240 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b241_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b241 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b242_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b242 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b243_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b243 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b244_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b244 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
