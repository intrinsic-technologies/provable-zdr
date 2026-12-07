import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Frozen
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Cmp.Operation

namespace ProvableZdr.Gate.Contracts.Wire
open ProvableZdr.Gate.Proof X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

def writeJump (i : Fin 4) : BitVec 64 :=
  (#v[0x400d93, 0x400e6f, 0x400f88, 0x401084] : Vector (BitVec 64) 4)[i]

def writeCC (i : Fin 4) : BitVec 4 := if i.val < 2 then 4 else 5

def writtenNext (i : Fin 4) : BitVec 64 := if i.val = 2 then 0x400f8e else 0x40108a

def failedNext (i : Fin 4) : BitVec 64 := if i.val < 2 then writeJump i + 6 else 0x4009a6

def instructionBytes (pc : BitVec 64) (n : Nat) := gateText.toListFrom (pc.toNat - 0x400000) n
def wireDisp32 (pc : BitVec 64) (off : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (gateText.readLE (pc.toNat - 0x400000 + off) 4)

theorem write_jump_targets : ∀ i : Fin 4,
    instructionBytes (writeJump i) 6 = 0x0f :: jccOpcode32 (writeCC i) :: immBytes 32 (wireDisp32 (writeJump i) 2) ∧
    branchTarget (writeJump i) 6 ((wireDisp32 (writeJump i) 2).signExtend 64) =
      (if i.val < 2 then writtenNext i else failedNext i) ∧
    writeJump i + 6 = (if i.val < 2 then failedNext i else writtenNext i) := by decide +kernel

/-- DOC and READY fall through to a JMP on a short write. Terminal FAIL
returns to the same JMP target for any syscall result. -/
def cleanupJump (i : Fin 3) : BitVec 64 :=
  (#v[0x400d99, 0x400e75, 0x40116f] : Vector (BitVec 64) 3)[i]

theorem write_cleanup_targets : ∀ i : Fin 3,
    instructionBytes (cleanupJump i) 5 = 0xe9 :: immBytes 32 (wireDisp32 (cleanupJump i) 1) ∧
    branchTarget (cleanupJump i) 5 ((wireDisp32 (cleanupJump i) 1).signExtend 64) = 0x4009a6 :=
  by decide +kernel

end ProvableZdr.Gate.Contracts.Wire
