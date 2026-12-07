import ProvableZdr.Gate.Frozen
import X86Proofs.Instructions.Branch.Triple

namespace ProvableZdr.Gate
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

/-- Branches following the clock syscall, the timespec checks and the six arithmetic operations. -/
def clockJump (i : Fin 9) : BitVec 64 :=
  (#v[0x4036e3, 0x4036f4, 0x403709, 0x403716, 0x40371f, 0x40372c, 0x403735,
    0x403752, 0x40375b] : Vector (BitVec 64) 9)[i]

def clockCC (i : Fin 9) : BitVec 4 := if i.val < 2 then 8 else if i.val = 2 then 7 else 0
def clockDisp (i : Fin 9) : BitVec 32 :=
  BitVec.ofNat 32 (gateText.readLE ((clockJump i).toNat - 0x400000 + 2) 4)
def clockBytes (i : Fin 9) := gateText.toListFrom ((clockJump i).toNat - 0x400000) 6

theorem clock_jump_encodings : ∀ i : Fin 9,
    clockBytes i = 0x0f :: jccOpcode32 (clockCC i) :: immBytes 32 (clockDisp i) ∧
    branchTarget (clockJump i) 6 ((clockDisp i).signExtend 64) = 0x40398d := by decide +kernel

end ProvableZdr.Gate
