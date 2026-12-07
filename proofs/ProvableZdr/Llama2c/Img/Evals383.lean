/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import ProvableZdr.Llama2c.Img.Fn.decfloat
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.decfloat

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] popR64Effect_components leaR32Effect_components
  cmpR32R32Effect_components movR32M32LowEffect_components testR32R32Effect_components
  cmpMImm8Effect_components subMImm8Effect_components

theorem_by b190_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b190 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b191_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b191 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b192_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b192 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b193_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b193 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b194_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b194 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b195_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b195 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b196_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b196 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b197_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b197 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b198_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b198 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b199_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b199 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b200_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b200 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b201_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b201 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b202_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b202 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b203_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b203 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b204_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b204 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b205_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b205 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b206_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b206 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b207_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b207 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b208_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b208 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b209_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b209 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b210_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b210 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.decfloat

namespace Fn.__floatscan

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR32Imm8Effect_components

-- b139: no step equation: x87-load: fld64Effect

theorem_by b0_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b0 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__floatscan

end ProvableZdr.Llama2c.Img
