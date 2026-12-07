import X86Proofs.Instructions.Sar.Operation
import P256.Proofs.Common.Instructions.Sar.Core
import P256.Proofs.Common.Instructions.Sar.Spec

namespace P256.Proofs.Common.Instructions

open X86 X86.Helpers X86Proofs

theorem sar_operation {σ : Type} (s : X86.State σ) (x : BitVec 64) (count : BitVec 8) :
    (X86.Instructions.Operations.SAR 64 x count).run s =
      let c := shiftCount 64 count
      let (r, flags) := sarSpec (StatusFlags.ofRFLAGS s.RFLAGS) (oracleBit s.oracle)
        (sarOracleAF s.oracle c) c x
      (.ok r, setFlags { s with oracle := oracleSkip s.oracle (sarOracleBits c) } flags) := by
  refine (X86Proofs.sar_operation s 64 (by decide) x count).trans ?_
  have bound := shiftCount_lt_64 64 count
  generalize shiftCount 64 count = c at bound ⊢
  have index : c - 1 < 64 := by omega
  simp [sarSpec, X86Proofs.sarSpec, sarOracleBits, X86Proofs.sarOracleBits,
    sarOracleAF, X86Proofs.sarOracleAF, BitVec.getElem_sshiftRight, index]

end P256.Proofs.Common.Instructions
