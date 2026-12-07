/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movsxd
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] leaR32Effect_components movsxdR64R32Effect_components
  cmpM8Imm8Effect_components movR64M64Effect_components addR64Imm8Effect_components movM8R8Effect
  storeEffect_components cmpR64M64Effect_components leaR64Effect_components
  movM64R64Effect_components movzxR32M8Effect_components movM64Imm32Effect_components
  cmpMImm8Effect_components subR64Imm8Effect_components subR64M64Effect_components
  addR64M64Effect_components movR32M32LowEffect_components testR32R32Effect_components

theorem_by b217_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b217 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b218_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b218 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b219_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b219 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b220_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b220 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b221_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b221 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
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
  lift_evaluated
  cfg_name_stores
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
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b227_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b227 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
