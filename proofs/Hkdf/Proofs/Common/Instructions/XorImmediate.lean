import X86Proofs.Instructions.Xor.Generated.Imm8.Triple
import X86Proofs.Step.Decode.Legacy0Opcode83
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import Hkdf.Proofs.Common.EffectCompose

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Instructions.XorImmediate
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def xorR64Imm8Effect (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) (s : RamState) : Effect :=
  let a := (Operand.reg dst : Operand 64).read s
  let b := imm.signExtend 64
  { rip := p + 4
    writes := [⟨(Operand.reg dst : Operand 64), a ^^^ b⟩]
    flags := some (xorFlags (a ^^^ b)) }

@[simp] theorem xorR64Imm8Effect_components (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8)
    (s : RamState) :
    (xorR64Imm8Effect p dst imm s).components = [.reg dst, .flags, .rip] := rfl

theorem xor_r64_imm8_effect_step [Bindings] (p : BitVec 64) (rex modrm : UInt8)
    (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (hreg : modrmReg modrm = 6) :
    StepEffect (fun s => s.RIP = p) (codeRange p (rex :: 0x83 :: modrm :: immBytes 8 imm))
      (xorR64Imm8Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm) := by
  exact X86Proofs.xor_r64_imm8_effect_step p rex modrm imm hrex hmod hreg

def xorR32Imm8Effect (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) (s : RamState) : Effect :=
  let a := (Operand.reg dst : Operand 32).read s
  let b := imm.signExtend 32
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), (a ^^^ b).setWidth 64⟩]
    flags := some (xorFlags (a ^^^ b)) }

@[simp] theorem xorR32Imm8Effect_components (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8)
    (s : RamState) :
    (xorR32Imm8Effect p len dst imm s).components = [.reg dst, .flags, .rip] := rfl

@[x86_local] theorem xorR64Imm8Effect_local (p : BitVec 64) (dst : BitVec 5) (imm : BitVec 8) :
    Effect.Local (xorR64Imm8Effect p dst imm) := by
  apply Hkdf.Proofs.Common.EffectCompose.Effect.Local.of_eq
  · intro s t h
    simp only [xorR64Imm8Effect, h.read_reg]
  · intro s
    simp [xorR64Imm8Effect, Write.Full, Operand.Full]

@[x86_local] theorem xorR32Imm8Effect_local (p : BitVec 64) (len : Nat) (dst : BitVec 5) (imm : BitVec 8) :
    Effect.Local (xorR32Imm8Effect p len dst imm) := by
  apply Hkdf.Proofs.Common.EffectCompose.Effect.Local.of_eq
  · intro s t h
    simp only [xorR32Imm8Effect, h.read_reg]
  · intro s
    simp [xorR32Imm8Effect, Write.Full, Operand.Full]

attribute [x86_compose] xorR64Imm8Effect xorR32Imm8Effect

end Hkdf.Proofs.Common.Instructions.XorImmediate
