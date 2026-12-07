import P256.Proofs.SecretKeyWrapper.Entry.CopyPre

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem copy_preserves_saved [Bindings] {initial s t : RamState} {input : ByteArray}
    (hs : Stack.Valid initial 560) (entry : GuardedEntry initial s input)
    (copy : CopyResult (returnBoundary initial) input s t) {offset : Nat} (ho : offset ≤ 48) :
    memLoad t.external (stackPtr initial - BitVec.ofNat 64 offset) 64 =
      memLoad s.external (stackPtr initial - BitVec.ofNat 64 offset) 64 := by
  apply memLoad_agrees_apart copy.agrees
  intro a len hc
  have he : a = (stackPtr s + 72) ∧ len = 32 := by simpa [copyComponents] using hc
  obtain ⟨rfl, rfl⟩ := he
  rw [show stackPtr s + 72 = stackPtr initial - 144 by
      rw [entry.rsp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact stack_sub_apart hs (a := 144) (b := offset) (na := 32) (nb := 8) (by decide) (by omega) (by decide) (by omega) (.inl (by omega))

end P256.Proofs.SecretKeyWrapper
