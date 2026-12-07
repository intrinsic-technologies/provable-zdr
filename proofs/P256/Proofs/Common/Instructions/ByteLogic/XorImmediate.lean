import P256.Proofs.Common.Encoding.Parser.ResultTag.Xor
import P256.Proofs.Common.EffectCompose

set_option autoImplicit false

open P256.Proofs.Common.Encoding.Parser.ResultTag (decodeLegacy0Opcode80_run_of_r6_register xorR8Imm8Effect xor_r8_imm8_form)

namespace P256.Proofs.Common.Instructions.ByteLogic

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

@[x86_local] theorem xorR8Imm8Effect_local (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    Effect.Local (xorR8Imm8Effect p len dst imm) := by
  apply P256.Proofs.Common.EffectCompose.Effect.Local.of_eq
  · intro s t h
    simp only [xorR8Imm8Effect, h.read_reg]
  · intro s
    simp [xorR8Imm8Effect, Write.Full, Operand.Full]

attribute [x86_compose] xorR8Imm8Effect

end P256.Proofs.Common.Instructions.ByteLogic
