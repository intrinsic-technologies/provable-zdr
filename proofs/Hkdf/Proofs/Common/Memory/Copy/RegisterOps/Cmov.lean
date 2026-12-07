import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Program.Effect
import X86Proofs.Program.ReadWrite.WriteResult
import X86Proofs.Instructions.Branch.Cond

open X86Proofs

namespace Hkdf.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess X86.Helpers

def cmovbR8RdxValue (s : RamState) : BitVec 64 :=
  if (StatusFlags.ofRFLAGS s.RFLAGS).CF then
    (Operand.reg 2 : Operand 64).read s
  else
    (Operand.reg 8 : Operand 64).read s

def cmovbR8RdxEffect (p : BitVec 64) (s : RamState) : Effect :=
  { rip := p + 4
    writes := [⟨(Operand.reg 8 : Operand 64), cmovbR8RdxValue s⟩] }

def cmovR64R64Value (cc : BitVec 4) (dst src : BitVec 5) (s : RamState) : BitVec 64 :=
  if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then
    (Operand.reg src : Operand 64).read s
  else
    (Operand.reg dst : Operand 64).read s

def cmovR64R64Effect (p : BitVec 64) (cc : BitVec 4) (dst src : BitVec 5)
    (s : RamState) : Effect :=
  { rip := p + 4
    writes := [⟨(Operand.reg dst : Operand 64), cmovR64R64Value cc dst src s⟩] }

theorem cmov_r64_r64_effect_step [Bindings] (p : BitVec 64) (rex op modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hop : op = 0x42 ∨ op = 0x45)
    (hmod : modrmMod modrm = 3) :
    StepEffect (fun s => s.RIP = p) (codeRange p [rex, 0x0f, op, modrm])
      (cmovR64R64Effect p (op.toBitVec.extractLsb' 0 4)
        (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
        (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))) := by
  intro s ready code ip
  rcases hop with rfl | rfl
  · exact X86Proofs.cmov_r64_r64_effect_step p 2 rex hrex modrm hmod
      (condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS)) s ready code ⟨ip, rfl⟩
  · exact X86Proofs.cmov_r64_r64_effect_step p 5 rex hrex modrm hmod
      (condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS)) s ready code ⟨ip, rfl⟩

theorem cmovb_r8_rdx_effect_step [Bindings] (p : BitVec 64) :
    StepEffect (fun s => s.RIP = p) (codeRange p [0x4c, 0x0f, 0x42, 0xc2])
      (cmovbR8RdxEffect p) :=
  cmov_r64_r64_effect_step p 0x4c 0x42 0xc2 (by simp [RexWPrefix])
    (Or.inl rfl) rfl

end Hkdf.Proofs.Common.Instructions
