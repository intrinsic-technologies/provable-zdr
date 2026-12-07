import P256.Proofs.Projective.Multiply.Machine.Lookup.Memory
import P256.Proofs.Projective.Copy

set_option autoImplicit false

open P256.Proofs.Program (CalleePre boundary_ne_program inProgram_of_textOffset programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.Projective.Multiply.Machine.Lookup

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem stack_sources_disjoint [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1044a0 768 96 496)
    {srcOffset dstOffset len : Nat} (srcBound : srcOffset ≤ 496) (dstBound : dstOffset ≤ 496)
    (src : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 srcOffset)
    (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 dstOffset)
    (apart : srcOffset + len ≤ dstOffset ∨ dstOffset + len ≤ srcOffset) :
    (t.regValue .rsi).toNat + len ≤ (t.regValue .rdi).toNat ∨
      (t.regValue .rdi).toNat + len ≤ (t.regValue .rsi).toNat := by
  have bounds := P256.Proofs.Program.stack_bounds pre.stack
  rw [src, dst, P256.Proofs.Program.stack_sub_toNat pre.stack srcBound, P256.Proofs.Program.stack_sub_toNat pre.stack dstBound]
  omega

end P256.Proofs.Projective.Multiply.Machine.Lookup
