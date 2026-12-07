/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmov
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.MovLoad
import X86Proofs.Lift.Generated.Values.MovStore
import X86Proofs.Lift.Generated.Values.Or
import X86Proofs.Lift.Generated.Values.Sub
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.vfscanf

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] movR32M32LowEffect_components cmpR32Imm8Effect_components
  testR32R32Effect_components addR64R64Effect_components movR64M64Effect_components
  subR64M64Effect_components addR64M64Effect_components cmpMImm8Effect_components
  movR32Imm32Effect_components cmovR32R32Effect_components movM64Imm32Effect_components
  orR32Imm8Effect_components movR64R64Effect_components pushEffect_components

theorem_by b258_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b258 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b259_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b259 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b260_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b260 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b261_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b261 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b262_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b262 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b263_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b263 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b265_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b265 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b266_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b266 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b267_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b267 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b268_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b268 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b269_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b269 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b270_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b270 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b271_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b271 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b272_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b272 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b273_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b273 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b274_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b274 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.vfscanf

end ProvableZdr.Llama2c.Img
