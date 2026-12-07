import P256.Proofs.Sec1.CountedBlock
import Crypto.TracedBlock

namespace P256.Proofs.Sec1.Affine.Uncompressed.Parse.Canonical
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Keep the instruction count and the final effect of an instrumented block. -/
theorem counted_of_trace [Bindings] {decode boundary pre code effect count}
    (traced : _root_.Crypto.TracedBlock decode boundary pre code effect count) :
    CountedBlock boundary pre code effect count := by
  intro s ready loaded hp
  obtain ⟨t,run,rd,ld,post,_⟩ := traced s ready loaded hp
  exact ⟨t,run,rd,ld,post⟩

end P256.Proofs.Sec1.Affine.Uncompressed.Parse.Canonical
