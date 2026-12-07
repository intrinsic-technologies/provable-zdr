import Hkdf.Proofs.Common.SHA256.Correctness

namespace Hkdf.Proofs.NewExpand.Expand
open Hkdf.Spec.Program Common.Machine Common.SHA256 X86 X86.Machine X86.UserProcess X86Proofs

/-- Select the SHA execution after the measured CALL and retain a property of its return state. -/
def SelectCompression [Bindings] (boundary : ReturnBoundary) (s : RamState) (hash : Array UInt32)
    (input : ByteArray) (count : Nat) (P : RamState → Prop) : Prop :=
  ∀ {c}, Advances boundary 1 s c → MemWritable s (pushAddr s) 8 → stackPtr c = pushAddr s →
    c.regValue .rdi = s.regValue .rdi → c.regValue .rsi = s.regValue .rsi →
    CompressionPre c boundary hash input count →
    ∃ t, CompressionResult c t boundary hash input ∧ P t

theorem SelectCompression.any [Bindings] (boundary : ReturnBoundary) (s : RamState)
    (hash : Array UInt32) (input : ByteArray) (count : Nat) :
    SelectCompression boundary s hash input count (fun _ => True) := by
  intro c _ _ _ _ _ pre
  obtain ⟨t,done⟩ := compression_correct pre
  exact ⟨t,done,trivial⟩

end Hkdf.Proofs.NewExpand.Expand
