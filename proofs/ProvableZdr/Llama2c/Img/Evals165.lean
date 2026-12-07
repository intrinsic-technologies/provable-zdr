/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Eval
import ProvableZdr.Llama2c.Img.Fn.__libc_free
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Call
import X86Proofs.Lift.Generated.Values.Cmp
import X86Proofs.Lift.Generated.Values.Cmpxchg
import X86Proofs.Lift.Generated.Values.Lea
import X86Proofs.Lift.Generated.Values.Mov
import X86Proofs.Lift.Generated.Values.Movzx
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Test

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

namespace Fn.__libc_free

section Steps

variable (cm : CodeMap) (mem : LinuxUser.KernelData)

attribute [local cfg_eval] addR32R32Effect_components cmpR32R32Effect_components
  movzxR32M8Effect_components leaR32Effect_components testR8R8Effect_components
  movR32R32Effect_components cmpxchgMRAtEffect_components addR64Imm8Effect_components
  popR64Effect_components retEffect_components cmpAlImm8Effect_components
  movR32M32LowEffect_components cmpR64Imm8Effect_components cmpM8Imm8Effect_components
  movM32R32LowEffect storeEffect_components

theorem_by b18_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b18 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b19_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b19 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b20_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b20 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b21_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b21 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b22_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b22 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b23_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b23 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b24_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b24 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b25_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b25 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b26_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b26 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b27_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b27 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

theorem_by b28_eval (π : Placement) (v : CFG.Values Value Reg.count) :
    (b28 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end Steps

end Fn.__libc_free

end ProvableZdr.Llama2c.Img
