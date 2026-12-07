/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cbw
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] cmpMImm8Effect_components movR64M64Effect_components
  movM64R64Effect_components testR64R64Effect_components movM32Imm32Effect storeEffect_components
  movM8Imm8RexEffect_components subR64M64Effect_components addR64M64Effect_components
  movR64R64Effect_components pushEffect_components addR32Imm8Effect_components cdqeEffect_components
  cmpM8Imm8Effect_components cmpR64M64Effect_components leaR64Effect_components
  movzxR32M8Effect_components

theorem_by b228_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b228 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b229_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b229 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b230_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b230 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b231_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b231 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b232_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b232 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b233_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b233 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b234_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b234 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b235_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b235 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b236_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b236 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b237_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b237 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
