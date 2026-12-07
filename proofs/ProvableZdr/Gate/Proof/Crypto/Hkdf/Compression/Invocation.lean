import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Prologue
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Epilogue
import Hkdf.Proofs.Common.SHA256.Entry.Zero

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

/-- Every raw instruction of a SHA compression call, up to and including its
return to the HKDF caller. Empty input uses the three-instruction return path. -/
theorem invocationTrace {initial : RamState} {b hash input count}
    (pre : CompressionPre initial b hash input count) :
    let steps := if count = 0 then 3 else 9 + (14 + (Decoded.instructions.length+3)*count + 1 + 8 + 8)
    ∃ final, Advances b steps initial final ∧ CompressionResult initial final b hash input ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b initial steps
        (fun a => (Stack.region initial 336).Contains a.toNat ∨ (Component.mem (initial.regValue .rdi) 32).Covers a) := by
  by_cases zero : count = 0
  · subst count
    simp only [ite_true]
    obtain ⟨_, _, _, _, _, first⟩ := branchTrace pre
    obtain ⟨u, final, prior, ready, pc, readable, target, ret, result, _⟩ := compression_correct_zero_observed pre
    obtain ⟨ws, lookup, empty⟩ := epilogueReturnRow pc ready readable target
    refine ⟨final, prior.trans ret, result, ?_⟩
    apply _root_.Crypto.StoreTrace.append (n := 2) (m := 1) (first.mono (fun _ h => h.elim)) prior
    exact _root_.Crypto.StoreTrace.one lookup (fun a hit => (empty a hit).elim)
  · simp only [zero, ite_false]
    have pos := Nat.zero_lt_of_ne_zero zero
    obtain ⟨start, prologueRun, _, opening⟩ := prologueTrace pre pos
    obtain ⟨s, final, entry, run, result, body⟩ := nonemptyAfterAllocation pre pos
    cases Option.some.inj (prologueRun.symm.trans entry)
    exact ⟨final, entry.trans run, result, (opening.mono (fun _ h => Or.inl h)).append entry body⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
