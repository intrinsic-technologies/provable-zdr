import P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution.Input

set_option autoImplicit false

namespace P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
  X86Proofs.Refine X86Proofs.PreVMRefine Prelude P256.Proofs.Program P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.SecretKeyFromBytes.Scalar

theorem output_nat256 {s : RamState} {address : BitVec 64} {words : Vector (BitVec 64) 4}
    (hw : WordsAt s.external address 64 words) (hr : Refine.Readable s.external address 32) :
    Nat256At s address (limbs words).toNat := by
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide)
  simp only [wordAddr, Nat.mul_zero, BitVec.add_zero] at h0
  change memLoad s.external (address+8) 64 = words[1] at h1
  change memLoad s.external (address+16) 64 = words[2] at h2
  change memLoad s.external (address+24) 64 = words[3] at h3
  have he : readLimbs s address = limbs words := by
    simp only [readLimbs, limbs, h0, h1, h2, h3]
  rw [← he]
  exact nat256At_readLimbs hr.present

variable [bindings : Bindings] {s t : RamState} {boundary : ReturnBoundary}

end P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution
