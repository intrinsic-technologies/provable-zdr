import X86Proofs.Instructions.Neg.Generated.R.Triple
import Crypto.Compat.Neg
import X86Proofs.Step.AfterStep
import X86Proofs.Step.LegacyStep
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Program.Effect

set_option autoImplicit false

open X86Proofs

namespace Hkdf.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess X86.Helpers

def negR8dEffect (p : BitVec 64) (s : RamState) : Effect :=
  let a := (Operand.reg 8 : Operand 32).read s
  { rip := p + 3
    writes := [⟨(Operand.reg 8 : Operand 64), (-a).setWidth 64⟩]
    flags := some (.ofStatusFlags (subSpec 0 a).2) }

theorem neg_r8d_effect_step [Bindings] (p : BitVec 64) :
    StepEffect (fun s => s.RIP = p) (codeRange p [0x41, 0xf7, 0xd8])
      (negR8dEffect p) := by
  have effect : X86Proofs.negR32Effect (τ := Ram) p 3 8 = negR8dEffect p := by
    funext s
    simp only [X86Proofs.negR32Effect, negR8dEffect, Crypto.Compat.neg_flags]
    rfl
  rw [← effect]
  exact X86Proofs.neg_r32_rex_effect_step p 0x41 0xd8 (by simp [RexNoWPrefix]) rfl rfl

end Hkdf.Proofs.Common.Instructions
