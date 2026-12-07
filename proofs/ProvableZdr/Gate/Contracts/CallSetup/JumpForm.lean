import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import LinuxUserProofs.Lift.Engine
import X86Proofs.Instructions.Branch.Triple

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.VM

inductive JumpForm where
  | jmp8 (disp : BitVec 8)
  | jmp32 (disp : BitVec 32)
  | jcc8 (cc : BitVec 4) (disp : BitVec 8)
  | jcc32 (cc : BitVec 4) (disp : BitVec 32)

def JumpForm.bytes : JumpForm → List UInt8
  | .jmp8 d => 0xeb :: immBytes 8 d
  | .jmp32 d => 0xe9 :: immBytes 32 d
  | .jcc8 cc d => jccOpcode8 cc :: immBytes 8 d
  | .jcc32 cc d => 0x0f :: jccOpcode32 cc :: immBytes 32 d

def JumpForm.length : JumpForm → Nat
  | .jmp8 _ | .jcc8 _ _ => 2
  | .jmp32 _ => 5
  | .jcc32 _ _ => 6

def JumpForm.target (pc : BitVec 64) : JumpForm → BitVec 64
  | .jmp8 d | .jcc8 _ d => branchTarget pc 2 (d.signExtend 64)
  | .jmp32 d => branchTarget pc 5 (d.signExtend 64)
  | .jcc32 _ d => branchTarget pc 6 (d.signExtend 64)

def JumpForm.conditional : JumpForm → Bool
  | .jmp8 _ | .jmp32 _ => false
  | .jcc8 .. | .jcc32 .. => true

/-- Decode the actual relative JMP/Jcc bytes at one measured instruction
boundary. Direct CALL's stack effects are handled by GateCallSite.enter. -/
def jumpAt (pc : Nat) : Option JumpForm := do
  guard (ReleasePC.reached pc)
  let byte := fun off => (Qemu.image.byte (0x23000 + (pc-0x400000) + off)).toNat
  let d32 := fun k => BitVec.ofNat 32 (byte k + 256*byte (k+1) + 65536*byte (k+2) + 16777216*byte (k+3))
  let op := byte 0
  if op == 0xeb then some (.jmp8 (BitVec.ofNat 8 (byte 1)))
  else if op == 0xe9 then some (.jmp32 (d32 1))
  else if 0x70 ≤ op && op < 0x80 then some (.jcc8 (BitVec.ofNat 4 (op-0x70)) (BitVec.ofNat 8 (byte 1)))
  else if op == 0x0f && 0x80 ≤ byte 1 && byte 1 < 0x90 then some (.jcc32 (BitVec.ofNat 4 (byte 1-0x80)) (d32 2))
  else none

/-- The fetch, displacement and fallthrough conditions needed by the
dynamic JMP/Jcc proof, verified over the placed gate text. -/
noncomputable def JumpForm.check (pc : BitVec 64) (f : JumpForm) : Bool :=
  let off := pc.toNat-0x400000
  let next := BitVec.add pc (BitVec.ofNat 64 f.length)
  decide (chunkedRead Img.textSection.bytes off f.length = f.bytes ∧
    f.length ≤ Img.textSection.bytes.chunkSize ∧ off + f.length ≤ Img.textSection.bytes.size ∧
    Img.textSection.address + BitVec.ofNat 64 off = pc ∧
    pc.toNat ∉ ReleasePC.repeatString ∧ refusalFree f.bytes = true ∧ f.bytes.length < 2^32 ∧
    (f.target pc).toNat < LinuxUserProofs.Memory.userLimit ∧ relativeBranchAt pc.toNat = some (f.target pc) ∧
    (f.conditional = true → previousStart next.toNat = some pc.toNat))

end ProvableZdr.Gate.Proof.CallSetup
