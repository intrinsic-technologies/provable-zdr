import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Step.Address
import X86Proofs.Program.ReadWrite.WriteResult
import X86Proofs.Instructions.Lea.Decode
import X86Proofs.Instructions.MovLoad.Step
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Step.LegacyStep
import X86Proofs.Instructions.MovStore.Decode

set_option autoImplicit false

namespace Hkdf.Proofs.Common.Instructions.Lea32

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def leaR32Effect (p : BitVec 64) (dst : BitVec 5) (am : AddrMode) (len : Nat)
    (s : RamState) : Effect :=
  { rip := p + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64),
      ((am.addr s (p + BitVec.ofNat 64 len)).setWidth 32).setWidth 64⟩] }

theorem lea_r32_effect_step [Bindings] (p : BitVec 64) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StepEffect (fun s => s.RIP = p) (codeRange p (rex :: 0x8D :: am.modrm reg :: am.tail))
      (leaR32Effect p (gprNumber 0 (rexR rex.toBitVec) reg) am (3 + am.tail.length)) := by
  exact X86Proofs.lea_r32_rex_effect_step p rex hrex reg am hv hx hb

theorem lea_r32_legacy_effect_step [Bindings] (p : BitVec 64)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StepEffect (fun s => s.RIP = p) (codeRange p (0x8D :: am.modrm reg :: am.tail))
      (leaR32Effect p (gprNumber 0 0 reg) am (2 + am.tail.length)) := by
  exact X86Proofs.lea_r32_effect_step p reg am hv hx hb

end Hkdf.Proofs.Common.Instructions.Lea32
