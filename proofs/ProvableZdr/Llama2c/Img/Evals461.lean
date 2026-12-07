/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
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

attribute [local cfg_eval] xorR32R32Effect_components movR64Imm32Effect_components
  movR32Imm32Effect_components movR64R64Effect_components pushEffect_components
  movR64M64Effect_components subR64M64Effect_components addR64M64Effect_components
  cmpMImm8Effect_components testR64R64Effect_components movM64R64Effect_components
  addR64R64Effect_components addR32Imm8Effect_components movM8R8Effect storeEffect_components

theorem_by b245_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b245 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b246_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b246 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b247_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b247 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b248_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b248 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b249_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b249 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b250_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b250 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b251_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b251 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
