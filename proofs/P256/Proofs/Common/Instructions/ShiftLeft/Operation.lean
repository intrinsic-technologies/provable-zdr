import X86Proofs.Instructions.Shl.Operation
import X86Proofs.Core.Shift
import P256.Proofs.Common.Instructions.ShiftLeft.Spec

namespace P256.Proofs.Common.Instructions.ShiftLeft

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

theorem shl_operation {σ : Type} (s : X86.State σ) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (x : BitVec n) (count : BitVec 8) :
    (X86.Instructions.Operations.SHL n x count).run s =
      let c := shiftCount n count
      let (r, flags) := shlSpec (StatusFlags.ofRFLAGS s.RFLAGS) (oracleBit s.oracle)
        (shlOracleAF s.oracle c) c x
      (.ok r, setFlags { s with oracle := oracleSkip s.oracle (shlOracleBits c) } flags) := by
  rw [X86Proofs.shl_operation s n hn x count]
  generalize shiftCount n count = c
  by_cases h0 : c = 0
  · simp [h0, shlSpec, X86Proofs.shlSpec, shlOracleBits, X86Proofs.shlOracleBits]
  by_cases h1 : c = 1
  · subst c
    simp [shlSpec, X86Proofs.shlSpec, shlOracleBits, X86Proofs.shlOracleBits,
      shlOracleAF, X86Proofs.shlOracleAF, Bool.xor]
  · simp [shlSpec, X86Proofs.shlSpec, shlOracleBits, X86Proofs.shlOracleBits,
      shlOracleAF, X86Proofs.shlOracleAF, h0, h1]

end P256.Proofs.Common.Instructions.ShiftLeft
