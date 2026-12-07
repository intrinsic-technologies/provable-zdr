/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Test
import X86Proofs.Lift.Generated.Values.Xor

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpR8Imm8Effect_components xorR32Imm8Effect_components
  addR64Imm8Effect_components movR32Imm32Effect_components movR32R32Effect_components
  movzxR32M8Effect_components movM8R8Effect storeEffect_components testR8R8Effect_components
  movM64Imm32Effect_components

theorem_by b158_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b158 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b159_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b159 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b160_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b160 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b161_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b161 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b162_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b162 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b163_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b163 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b164_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b164 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b165_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b165 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b166_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b166 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
