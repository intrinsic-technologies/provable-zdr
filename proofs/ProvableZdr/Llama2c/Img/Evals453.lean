/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Nop
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movzxR32M8Effect_components movzxR32R8Effect_components
  leaR64Effect_components nopEffect_components cmpR32R32Effect_components movM8R8Effect
  storeEffect_components addR64Imm8Effect_components addR32Imm8Effect_components
  cdqeEffect_components cmpR8Imm8Effect_components testR8R8Effect_components
  movR32R32Effect_components movM64Imm32Effect_components movR64M64Effect_components
  movR32M32Effect_components movM64R64Effect_components testR32R32Effect_components

theorem_by b167_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b167 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b168_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b168 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b169_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b169 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b170_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b170 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b171_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b171 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b172_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b172 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b173_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b173 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b174_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b174 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b175_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b175 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b176_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b176 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b177_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b177 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
